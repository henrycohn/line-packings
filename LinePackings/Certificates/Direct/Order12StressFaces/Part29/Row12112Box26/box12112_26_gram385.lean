module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram384_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_26_gram385_run0 : Option (Grid 12) := box12112_26_gram385_run0Rows.map Grid.ofRows
private theorem box12112_26_gram385_run0_eq : (box12112_26_gram384_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram385_run0 := by decide +kernel

private theorem box12112_26_gram385_run : box12112_26_gram384_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram385_run0 :=
  box12112_26_gram385_run0_eq

private def box12112_26_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram385_run0 0 0 3 6 (-50643487233730) false).map Grid.toRows)
private def box12112_26_gram385_left : Option (Grid 12) := box12112_26_gram385_leftRows.map Grid.ofRows
private theorem box12112_26_gram385_left_eq : splitChild? row12112Orientation.signs box12112_26_gram385_run0 0 0 3 6 (-50643487233730) false = box12112_26_gram385_left := by decide +kernel

private def box12112_26_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram385_run0 0 0 3 6 (-50643487233730) true).map Grid.toRows)
private def box12112_26_gram385_right : Option (Grid 12) := box12112_26_gram385_rightRows.map Grid.ofRows
private theorem box12112_26_gram385_right_eq : splitChild? row12112Orientation.signs box12112_26_gram385_run0 0 0 3 6 (-50643487233730) true = box12112_26_gram385_right := by decide +kernel

private def box12112_26_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032))).map Grid.toRows)
private def box12112_26_gram386_run0 : Option (Grid 12) := box12112_26_gram386_run0Rows.map Grid.ofRows
private theorem box12112_26_gram386_run0_eq : (box12112_26_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032)) = box12112_26_gram386_run0 := by decide +kernel

private theorem box12112_26_gram386_run : box12112_26_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032) = box12112_26_gram386_run0 :=
  box12112_26_gram386_run0_eq

private def box12112_26_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram386_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram386_left : Option (Grid 12) := box12112_26_gram386_leftRows.map Grid.ofRows
private theorem box12112_26_gram386_left_eq : splitChild? row12112Orientation.signs box12112_26_gram386_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram386_left := by decide +kernel

private def box12112_26_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram386_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram386_right : Option (Grid 12) := box12112_26_gram386_rightRows.map Grid.ofRows
private theorem box12112_26_gram386_right_eq : splitChild? row12112Orientation.signs box12112_26_gram386_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram386_right := by decide +kernel

private theorem box12112_26_gram387_run : box12112_26_gram386_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram386_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram386_left

private def box12112_26_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram386_left 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram387_left : Option (Grid 12) := box12112_26_gram387_leftRows.map Grid.ofRows
private theorem box12112_26_gram387_left_eq : splitChild? row12112Orientation.signs box12112_26_gram386_left 0 0 2 3 (43561436595945) false = box12112_26_gram387_left := by decide +kernel

private def box12112_26_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram386_left 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram387_right : Option (Grid 12) := box12112_26_gram387_rightRows.map Grid.ofRows
private theorem box12112_26_gram387_right_eq : splitChild? row12112Orientation.signs box12112_26_gram386_left 0 0 2 3 (43561436595945) true = box12112_26_gram387_right := by decide +kernel

private def box12112_26_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram387_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130))).map Grid.toRows)
private def box12112_26_gram388_run0 : Option (Grid 12) := box12112_26_gram388_run0Rows.map Grid.ofRows
private theorem box12112_26_gram388_run0_eq : (box12112_26_gram387_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130)) = box12112_26_gram388_run0 := by decide +kernel

private theorem box12112_26_gram388_run : box12112_26_gram387_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130) = box12112_26_gram388_run0 :=
  box12112_26_gram388_run0_eq

private def box12112_26_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram388_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram388_left : Option (Grid 12) := box12112_26_gram388_leftRows.map Grid.ofRows
private theorem box12112_26_gram388_left_eq : splitChild? row12112Orientation.signs box12112_26_gram388_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram388_left := by decide +kernel

private def box12112_26_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram388_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram388_right : Option (Grid 12) := box12112_26_gram388_rightRows.map Grid.ofRows
private theorem box12112_26_gram388_right_eq : splitChild? row12112Orientation.signs box12112_26_gram388_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram388_right := by decide +kernel

private def box12112_26_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram388_left.bind (run row12112Orientation.signs 8 0x43109362403143109286653261324031))).map Grid.toRows)
private def box12112_26_gram389_run0 : Option (Grid 12) := box12112_26_gram389_run0Rows.map Grid.ofRows
private theorem box12112_26_gram389_run0_eq : (box12112_26_gram388_left.bind (run row12112Orientation.signs 8 0x43109362403143109286653261324031)) = box12112_26_gram389_run0 := by decide +kernel

private theorem box12112_26_gram389_run : box12112_26_gram388_left.bind (run row12112Orientation.signs 8 0x43109362403143109286653261324031) = box12112_26_gram389_run0 :=
  box12112_26_gram389_run0_eq

private def box12112_26_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram389_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram389_left : Option (Grid 12) := box12112_26_gram389_leftRows.map Grid.ofRows
private theorem box12112_26_gram389_left_eq : splitChild? row12112Orientation.signs box12112_26_gram389_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram389_left := by decide +kernel

private def box12112_26_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram389_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram389_right : Option (Grid 12) := box12112_26_gram389_rightRows.map Grid.ofRows
private theorem box12112_26_gram389_right_eq : splitChild? row12112Orientation.signs box12112_26_gram389_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram389_right := by decide +kernel

private def box12112_26_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram389_left.bind (run row12112Orientation.signs 11 0x98628652659882969586928692859563658253828632))).map Grid.toRows)
private def box12112_26_gram390_run0 : Option (Grid 12) := box12112_26_gram390_run0Rows.map Grid.ofRows
private theorem box12112_26_gram390_run0_eq : (box12112_26_gram389_left.bind (run row12112Orientation.signs 11 0x98628652659882969586928692859563658253828632)) = box12112_26_gram390_run0 := by decide +kernel

private theorem box12112_26_gram390_run : box12112_26_gram389_left.bind (run row12112Orientation.signs 11 0x98628652659882969586928692859563658253828632) = box12112_26_gram390_run0 :=
  box12112_26_gram390_run0_eq

def box12112_26_gram390 : Tree 12 := .close 11 0x98628652659882969586928692859563658253828632
private theorem box12112_26_gram390_checked : box12112_26_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram390_run (by decide +kernel)

private def box12112_26_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram389_right.bind (run row12112Orientation.signs 25 0x9683864343824281436184314321429661946431648061949182936243818431648092869285956384536582538286328132))).map Grid.toRows)
private def box12112_26_gram391_run0 : Option (Grid 12) := box12112_26_gram391_run0Rows.map Grid.ofRows
private theorem box12112_26_gram391_run0_eq : (box12112_26_gram389_right.bind (run row12112Orientation.signs 25 0x9683864343824281436184314321429661946431648061949182936243818431648092869285956384536582538286328132)) = box12112_26_gram391_run0 := by decide +kernel

private theorem box12112_26_gram391_run : box12112_26_gram389_right.bind (run row12112Orientation.signs 25 0x9683864343824281436184314321429661946431648061949182936243818431648092869285956384536582538286328132) = box12112_26_gram391_run0 :=
  box12112_26_gram391_run0_eq

def box12112_26_gram391 : Tree 12 := .close 25 0x9683864343824281436184314321429661946431648061949182936243818431648092869285956384536582538286328132
private theorem box12112_26_gram391_checked : box12112_26_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram391_run (by decide +kernel)

def box12112_26_gram389 : Tree 12 := .split 8 0x43109362403143109286653261324031 2 8 (-106910469005981) box12112_26_gram390 box12112_26_gram391
private theorem box12112_26_gram389_checked : box12112_26_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram388_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram389_run box12112_26_gram389_left_eq box12112_26_gram389_right_eq box12112_26_gram390_checked box12112_26_gram391_checked

private def box12112_26_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram388_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b2634310b37240314310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031))).map Grid.toRows)
private def box12112_26_gram392_run0 : Option (Grid 12) := box12112_26_gram392_run0Rows.map Grid.ofRows
private theorem box12112_26_gram392_run0_eq : (box12112_26_gram388_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b2634310b37240314310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031)) = box12112_26_gram392_run0 := by decide +kernel

private theorem box12112_26_gram392_run : box12112_26_gram388_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b2634310b37240314310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031) = box12112_26_gram392_run0 :=
  box12112_26_gram392_run0_eq

private def box12112_26_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram392_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram392_left : Option (Grid 12) := box12112_26_gram392_leftRows.map Grid.ofRows
private theorem box12112_26_gram392_left_eq : splitChild? row12112Orientation.signs box12112_26_gram392_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram392_left := by decide +kernel

private def box12112_26_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram392_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram392_right : Option (Grid 12) := box12112_26_gram392_rightRows.map Grid.ofRows
private theorem box12112_26_gram392_right_eq : splitChild? row12112Orientation.signs box12112_26_gram392_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram392_right := by decide +kernel

private def box12112_26_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram392_left.bind (run row12112Orientation.signs 32 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba42966194b563b26364534253b372b432431054bab563b263b372b4324231403142969183b263b372936265324381648092867283b26384535382b37286328132))).map Grid.toRows)
private def box12112_26_gram393_run0 : Option (Grid 12) := box12112_26_gram393_run0Rows.map Grid.ofRows
private theorem box12112_26_gram393_run0_eq : (box12112_26_gram392_left.bind (run row12112Orientation.signs 32 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba42966194b563b26364534253b372b432431054bab563b263b372b4324231403142969183b263b372936265324381648092867283b26384535382b37286328132)) = box12112_26_gram393_run0 := by decide +kernel

private def box12112_26_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram393_run0.bind (run row12112Orientation.signs 19 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba))).map Grid.toRows)
private def box12112_26_gram393_run32 : Option (Grid 12) := box12112_26_gram393_run32Rows.map Grid.ofRows
private theorem box12112_26_gram393_run32_eq : (box12112_26_gram393_run0.bind (run row12112Orientation.signs 19 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba)) = box12112_26_gram393_run32 := by decide +kernel

private theorem box12112_26_gram393_run : box12112_26_gram392_left.bind (run row12112Orientation.signs 51 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba42966194b563b26364534253b372b432431054bab563b263b372b4324231403142969183b263b372936265324381648092867283b26384535382b37286328132) = box12112_26_gram393_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba42966194b563b26364534253b372b432431054bab563b263b372b4324231403142969183b263b372936265324381648092867283b26384535382b37286328132 box12112_26_gram393_run0_eq (box12112_26_gram393_run32_eq)

def box12112_26_gram393 : Tree 12 := .close 51 0x8164648384638163614343b24281436184314321618442638163645343b2b3728431432154ba42966194b563b26364534253b372b432431054bab563b263b372b4324231403142969183b263b372936265324381648092867283b26384535382b37286328132
private theorem box12112_26_gram393_checked : box12112_26_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram393_run (by decide +kernel)

private def box12112_26_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram392_right.bind (run row12112Orientation.signs 32 0x618484636453864343b28431431054bab387429686b3b873b863b563b263b4326431423140316480b3874296b873b863438184316480b387b87365825382b83286328132))).map Grid.toRows)
private def box12112_26_gram394_run0 : Option (Grid 12) := box12112_26_gram394_run0Rows.map Grid.ofRows
private theorem box12112_26_gram394_run0_eq : (box12112_26_gram392_right.bind (run row12112Orientation.signs 32 0x618484636453864343b28431431054bab387429686b3b873b863b563b263b4326431423140316480b3874296b873b863438184316480b387b87365825382b83286328132)) = box12112_26_gram394_run0 := by decide +kernel

private def box12112_26_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram394_run0.bind (run row12112Orientation.signs 2 0x61848463))).map Grid.toRows)
private def box12112_26_gram394_run32 : Option (Grid 12) := box12112_26_gram394_run32Rows.map Grid.ofRows
private theorem box12112_26_gram394_run32_eq : (box12112_26_gram394_run0.bind (run row12112Orientation.signs 2 0x61848463)) = box12112_26_gram394_run32 := by decide +kernel

private theorem box12112_26_gram394_run : box12112_26_gram392_right.bind (run row12112Orientation.signs 34 0x618484636453864343b28431431054bab387429686b3b873b863b563b263b4326431423140316480b3874296b873b863438184316480b387b87365825382b83286328132) = box12112_26_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x618484636453864343b28431431054bab387429686b3b873b863b563b263b4326431423140316480b3874296b873b863438184316480b387b87365825382b83286328132 box12112_26_gram394_run0_eq (box12112_26_gram394_run32_eq)

def box12112_26_gram394 : Tree 12 := .close 34 0x618484636453864343b28431431054bab387429686b3b873b863b563b263b4326431423140316480b3874296b873b863438184316480b387b87365825382b83286328132
private theorem box12112_26_gram394_checked : box12112_26_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram394_run (by decide +kernel)

def box12112_26_gram392 : Tree 12 := .split 27 0xb263b372b263b372b2634310b37240314310b2639263b372403143109283b263b3729362403143109286b27676838632613260324031 2 8 (-106910469005981) box12112_26_gram393 box12112_26_gram394
private theorem box12112_26_gram392_checked : box12112_26_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram388_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram392_run box12112_26_gram392_left_eq box12112_26_gram392_right_eq box12112_26_gram393_checked box12112_26_gram394_checked

def box12112_26_gram388 : Tree 12 := .split 7 0x4381813272838163863261322130 3 6 (-62435248829904) box12112_26_gram389 box12112_26_gram392
private theorem box12112_26_gram388_checked : box12112_26_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram388_run box12112_26_gram388_left_eq box12112_26_gram388_right_eq box12112_26_gram389_checked box12112_26_gram392_checked

private def box12112_26_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram387_right.bind (run row12112Orientation.signs 12 0x928393629271918281328152713251327283516261322130))).map Grid.toRows)
private def box12112_26_gram395_run0 : Option (Grid 12) := box12112_26_gram395_run0Rows.map Grid.ofRows
private theorem box12112_26_gram395_run0_eq : (box12112_26_gram387_right.bind (run row12112Orientation.signs 12 0x928393629271918281328152713251327283516261322130)) = box12112_26_gram395_run0 := by decide +kernel

private theorem box12112_26_gram395_run : box12112_26_gram387_right.bind (run row12112Orientation.signs 12 0x928393629271918281328152713251327283516261322130) = box12112_26_gram395_run0 :=
  box12112_26_gram395_run0_eq

private def box12112_26_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram395_run0 0 0 3 6 (-62435248829904) false).map Grid.toRows)
private def box12112_26_gram395_left : Option (Grid 12) := box12112_26_gram395_leftRows.map Grid.ofRows
private theorem box12112_26_gram395_left_eq : splitChild? row12112Orientation.signs box12112_26_gram395_run0 0 0 3 6 (-62435248829904) false = box12112_26_gram395_left := by decide +kernel

private def box12112_26_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram395_run0 0 0 3 6 (-62435248829904) true).map Grid.toRows)
private def box12112_26_gram395_right : Option (Grid 12) := box12112_26_gram395_rightRows.map Grid.ofRows
private theorem box12112_26_gram395_right_eq : splitChild? row12112Orientation.signs box12112_26_gram395_run0 0 0 3 6 (-62435248829904) true = box12112_26_gram395_right := by decide +kernel

private def box12112_26_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram395_left.bind (run row12112Orientation.signs 15 0x928692769285768372839563958265828632829692639362928686326532))).map Grid.toRows)
private def box12112_26_gram396_run0 : Option (Grid 12) := box12112_26_gram396_run0Rows.map Grid.ofRows
private theorem box12112_26_gram396_run0_eq : (box12112_26_gram395_left.bind (run row12112Orientation.signs 15 0x928692769285768372839563958265828632829692639362928686326532)) = box12112_26_gram396_run0 := by decide +kernel

private theorem box12112_26_gram396_run : box12112_26_gram395_left.bind (run row12112Orientation.signs 15 0x928692769285768372839563958265828632829692639362928686326532) = box12112_26_gram396_run0 :=
  box12112_26_gram396_run0_eq

def box12112_26_gram396 : Tree 12 := .close 15 0x928692769285768372839563958265828632829692639362928686326532
private theorem box12112_26_gram396_checked : box12112_26_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram396_run (by decide +kernel)

private def box12112_26_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram395_right.bind (run row12112Orientation.signs 2 0x65326032))).map Grid.toRows)
private def box12112_26_gram397_run0 : Option (Grid 12) := box12112_26_gram397_run0Rows.map Grid.ofRows
private theorem box12112_26_gram397_run0_eq : (box12112_26_gram395_right.bind (run row12112Orientation.signs 2 0x65326032)) = box12112_26_gram397_run0 := by decide +kernel

private theorem box12112_26_gram397_run : box12112_26_gram395_right.bind (run row12112Orientation.signs 2 0x65326032) = box12112_26_gram397_run0 :=
  box12112_26_gram397_run0_eq

private def box12112_26_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram397_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram397_left : Option (Grid 12) := box12112_26_gram397_leftRows.map Grid.ofRows
private theorem box12112_26_gram397_left_eq : splitChild? row12112Orientation.signs box12112_26_gram397_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram397_left := by decide +kernel

private def box12112_26_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram397_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram397_right : Option (Grid 12) := box12112_26_gram397_rightRows.map Grid.ofRows
private theorem box12112_26_gram397_right_eq : splitChild? row12112Orientation.signs box12112_26_gram397_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram397_right := by decide +kernel

private def box12112_26_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram397_left.bind (run row12112Orientation.signs 10 0x8296928595639582936292869283658253828632))).map Grid.toRows)
private def box12112_26_gram398_run0 : Option (Grid 12) := box12112_26_gram398_run0Rows.map Grid.ofRows
private theorem box12112_26_gram398_run0_eq : (box12112_26_gram397_left.bind (run row12112Orientation.signs 10 0x8296928595639582936292869283658253828632)) = box12112_26_gram398_run0 := by decide +kernel

private theorem box12112_26_gram398_run : box12112_26_gram397_left.bind (run row12112Orientation.signs 10 0x8296928595639582936292869283658253828632) = box12112_26_gram398_run0 :=
  box12112_26_gram398_run0_eq

def box12112_26_gram398 : Tree 12 := .close 10 0x8296928595639582936292869283658253828632
private theorem box12112_26_gram398_checked : box12112_26_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram397_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram398_run (by decide +kernel)

private def box12112_26_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram397_right.bind (run row12112Orientation.signs 23 0x86424281425186418431432143105496429692869285619495639582936264804031438165825382863281328032))).map Grid.toRows)
private def box12112_26_gram399_run0 : Option (Grid 12) := box12112_26_gram399_run0Rows.map Grid.ofRows
private theorem box12112_26_gram399_run0_eq : (box12112_26_gram397_right.bind (run row12112Orientation.signs 23 0x86424281425186418431432143105496429692869285619495639582936264804031438165825382863281328032)) = box12112_26_gram399_run0 := by decide +kernel

private theorem box12112_26_gram399_run : box12112_26_gram397_right.bind (run row12112Orientation.signs 23 0x86424281425186418431432143105496429692869285619495639582936264804031438165825382863281328032) = box12112_26_gram399_run0 :=
  box12112_26_gram399_run0_eq

def box12112_26_gram399 : Tree 12 := .close 23 0x86424281425186418431432143105496429692869285619495639582936264804031438165825382863281328032
private theorem box12112_26_gram399_checked : box12112_26_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram397_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram399_run (by decide +kernel)

def box12112_26_gram397 : Tree 12 := .split 2 0x65326032 2 8 (-106910469005981) box12112_26_gram398 box12112_26_gram399
private theorem box12112_26_gram397_checked : box12112_26_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram397_run box12112_26_gram397_left_eq box12112_26_gram397_right_eq box12112_26_gram398_checked box12112_26_gram399_checked

def box12112_26_gram395 : Tree 12 := .split 12 0x928393629271918281328152713251327283516261322130 3 6 (-62435248829904) box12112_26_gram396 box12112_26_gram397
private theorem box12112_26_gram395_checked : box12112_26_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram395_run box12112_26_gram395_left_eq box12112_26_gram395_right_eq box12112_26_gram396_checked box12112_26_gram397_checked

def box12112_26_gram387 : Tree 12 := .split 0 0x0 2 3 (43561436595945) box12112_26_gram388 box12112_26_gram395
private theorem box12112_26_gram387_checked : box12112_26_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram387_run box12112_26_gram387_left_eq box12112_26_gram387_right_eq box12112_26_gram388_checked box12112_26_gram395_checked

private def box12112_26_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_26_gram400_run0 : Option (Grid 12) := box12112_26_gram400_run0Rows.map Grid.ofRows
private theorem box12112_26_gram400_run0_eq : (box12112_26_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_26_gram400_run0 := by decide +kernel

private theorem box12112_26_gram400_run : box12112_26_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_26_gram400_run0 :=
  box12112_26_gram400_run0_eq

private def box12112_26_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram400_run0 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram400_left : Option (Grid 12) := box12112_26_gram400_leftRows.map Grid.ofRows
private theorem box12112_26_gram400_left_eq : splitChild? row12112Orientation.signs box12112_26_gram400_run0 0 0 2 3 (43561436595945) false = box12112_26_gram400_left := by decide +kernel

private def box12112_26_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram400_run0 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram400_right : Option (Grid 12) := box12112_26_gram400_rightRows.map Grid.ofRows
private theorem box12112_26_gram400_right_eq : splitChild? row12112Orientation.signs box12112_26_gram400_run0 0 0 2 3 (43561436595945) true = box12112_26_gram400_right := by decide +kernel

private def box12112_26_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram400_left.bind (run row12112Orientation.signs 27 0x843284618641843143106184648343828431423140314310421043814031431081326132438140312180813243818163863261322130))).map Grid.toRows)
private def box12112_26_gram401_run0 : Option (Grid 12) := box12112_26_gram401_run0Rows.map Grid.ofRows
private theorem box12112_26_gram401_run0_eq : (box12112_26_gram400_left.bind (run row12112Orientation.signs 27 0x843284618641843143106184648343828431423140314310421043814031431081326132438140312180813243818163863261322130)) = box12112_26_gram401_run0 := by decide +kernel

private theorem box12112_26_gram401_run : box12112_26_gram400_left.bind (run row12112Orientation.signs 27 0x843284618641843143106184648343828431423140314310421043814031431081326132438140312180813243818163863261322130) = box12112_26_gram401_run0 :=
  box12112_26_gram401_run0_eq

def box12112_26_gram401 : Tree 12 := .close 27 0x843284618641843143106184648343828431423140314310421043814031431081326132438140312180813243818163863261322130
private theorem box12112_26_gram401_checked : box12112_26_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram401_run (by decide +kernel)

private def box12112_26_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram400_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_26_gram402_run0 : Option (Grid 12) := box12112_26_gram402_run0Rows.map Grid.ofRows
private theorem box12112_26_gram402_run0_eq : (box12112_26_gram400_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_26_gram402_run0 := by decide +kernel

private theorem box12112_26_gram402_run : box12112_26_gram400_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_26_gram402_run0 :=
  box12112_26_gram402_run0_eq

def box12112_26_gram402 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_26_gram402_checked : box12112_26_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram402_run (by decide +kernel)

def box12112_26_gram400 : Tree 12 := .split 3 0x863242858652 2 3 (43561436595945) box12112_26_gram401 box12112_26_gram402
private theorem box12112_26_gram400_checked : box12112_26_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram400_run box12112_26_gram400_left_eq box12112_26_gram400_right_eq box12112_26_gram401_checked box12112_26_gram402_checked

def box12112_26_gram386 : Tree 12 := .split 4 0x6130867365326032 2 8 (-95592158019745) box12112_26_gram387 box12112_26_gram400
private theorem box12112_26_gram386_checked : box12112_26_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram386_run box12112_26_gram386_left_eq box12112_26_gram386_right_eq box12112_26_gram387_checked box12112_26_gram400_checked

private def box12112_26_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_26_gram403_run0 : Option (Grid 12) := box12112_26_gram403_run0Rows.map Grid.ofRows
private theorem box12112_26_gram403_run0_eq : (box12112_26_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_26_gram403_run0 := by decide +kernel

private theorem box12112_26_gram403_run : box12112_26_gram385_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_26_gram403_run0 :=
  box12112_26_gram403_run0_eq

private def box12112_26_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram403_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram403_left : Option (Grid 12) := box12112_26_gram403_leftRows.map Grid.ofRows
private theorem box12112_26_gram403_left_eq : splitChild? row12112Orientation.signs box12112_26_gram403_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram403_left := by decide +kernel

private def box12112_26_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram403_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram403_right : Option (Grid 12) := box12112_26_gram403_rightRows.map Grid.ofRows
private theorem box12112_26_gram403_right_eq : splitChild? row12112Orientation.signs box12112_26_gram403_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram403_right := by decide +kernel

private theorem box12112_26_gram404_run : box12112_26_gram403_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram403_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram403_left

private def box12112_26_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram403_left 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram404_left : Option (Grid 12) := box12112_26_gram404_leftRows.map Grid.ofRows
private theorem box12112_26_gram404_left_eq : splitChild? row12112Orientation.signs box12112_26_gram403_left 0 0 2 3 (43561436595945) false = box12112_26_gram404_left := by decide +kernel

private def box12112_26_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram403_left 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram404_right : Option (Grid 12) := box12112_26_gram404_rightRows.map Grid.ofRows
private theorem box12112_26_gram404_right_eq : splitChild? row12112Orientation.signs box12112_26_gram403_left 0 0 2 3 (43561436595945) true = box12112_26_gram404_right := by decide +kernel

private def box12112_26_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram404_left.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b372b8324031b263b37243819283b173b2635163b37293626532813251329286b2767683728381635163538251628632613260322130))).map Grid.toRows)
private def box12112_26_gram405_run0 : Option (Grid 12) := box12112_26_gram405_run0Rows.map Grid.ofRows
private theorem box12112_26_gram405_run0_eq : (box12112_26_gram404_left.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b372b8324031b263b37243819283b173b2635163b37293626532813251329286b2767683728381635163538251628632613260322130)) = box12112_26_gram405_run0 := by decide +kernel

private def box12112_26_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram405_run0.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b832))).map Grid.toRows)
private def box12112_26_gram405_run32 : Option (Grid 12) := box12112_26_gram405_run32Rows.map Grid.ofRows
private theorem box12112_26_gram405_run32_eq : (box12112_26_gram405_run0.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b832)) = box12112_26_gram405_run32 := by decide +kernel

private def box12112_26_gram405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram405_run32.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251))).map Grid.toRows)
private def box12112_26_gram405_run64 : Option (Grid 12) := box12112_26_gram405_run64Rows.map Grid.ofRows
private theorem box12112_26_gram405_run64_eq : (box12112_26_gram405_run32.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251)) = box12112_26_gram405_run64 := by decide +kernel

private def box12112_26_gram405_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram405_run64.bind (run row12112Orientation.signs 3 0x543151baa1b8))).map Grid.toRows)
private def box12112_26_gram405_run96 : Option (Grid 12) := box12112_26_gram405_run96Rows.map Grid.ofRows
private theorem box12112_26_gram405_run96_eq : (box12112_26_gram405_run64.bind (run row12112Orientation.signs 3 0x543151baa1b8)) = box12112_26_gram405_run96 := by decide +kernel

private theorem box12112_26_gram405_run : box12112_26_gram404_left.bind (run row12112Orientation.signs 99 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b372b8324031b263b37243819283b173b2635163b37293626532813251329286b2767683728381635163538251628632613260322130) = box12112_26_gram405_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b372b8324031b263b37243819283b173b2635163b37293626532813251329286b2767683728381635163538251628632613260322130 box12112_26_gram405_run0_eq (run_from_eq row12112Orientation.signs 32 35 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b832 box12112_26_gram405_run32_eq (run_from_eq row12112Orientation.signs 32 3 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251 box12112_26_gram405_run64_eq (box12112_26_gram405_run96_eq)))

def box12112_26_gram405 : Tree 12 := .close 99 0x543151baa1b8a8b5b1a4a154b873516343b2b532b432b1325132423154bab38742965386b453645343b2b832b5326532425154bab387538686b3b873b263b832b532b4324251431054bab3874296b873b263b832b532b432403164804310b3874296b873b263b8328431403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b372b8324031b263b37243819283b173b2635163b37293626532813251329286b2767683728381635163538251628632613260322130
private theorem box12112_26_gram405_checked : box12112_26_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram405_run (by decide +kernel)

private def box12112_26_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram404_right.bind (run row12112Orientation.signs 5 0x81635162863261322130))).map Grid.toRows)
private def box12112_26_gram406_run0 : Option (Grid 12) := box12112_26_gram406_run0Rows.map Grid.ofRows
private theorem box12112_26_gram406_run0_eq : (box12112_26_gram404_right.bind (run row12112Orientation.signs 5 0x81635162863261322130)) = box12112_26_gram406_run0 := by decide +kernel

private theorem box12112_26_gram406_run : box12112_26_gram404_right.bind (run row12112Orientation.signs 5 0x81635162863261322130) = box12112_26_gram406_run0 :=
  box12112_26_gram406_run0_eq

private def box12112_26_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram406_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram406_left : Option (Grid 12) := box12112_26_gram406_leftRows.map Grid.ofRows
private theorem box12112_26_gram406_left_eq : splitChild? row12112Orientation.signs box12112_26_gram406_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram406_left := by decide +kernel

private def box12112_26_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram406_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram406_right : Option (Grid 12) := box12112_26_gram406_rightRows.map Grid.ofRows
private theorem box12112_26_gram406_right_eq : splitChild? row12112Orientation.signs box12112_26_gram406_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram406_right := by decide +kernel

private def box12112_26_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram406_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032))).map Grid.toRows)
private def box12112_26_gram407_run0 : Option (Grid 12) := box12112_26_gram407_run0Rows.map Grid.ofRows
private theorem box12112_26_gram407_run0_eq : (box12112_26_gram406_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032)) = box12112_26_gram407_run0 := by decide +kernel

private theorem box12112_26_gram407_run : box12112_26_gram406_left.bind (run row12112Orientation.signs 5 0xb376b165768361326032) = box12112_26_gram407_run0 :=
  box12112_26_gram407_run0_eq

private def box12112_26_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram407_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram407_left : Option (Grid 12) := box12112_26_gram407_leftRows.map Grid.ofRows
private theorem box12112_26_gram407_left_eq : splitChild? row12112Orientation.signs box12112_26_gram407_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram407_left := by decide +kernel

private def box12112_26_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram407_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram407_right : Option (Grid 12) := box12112_26_gram407_rightRows.map Grid.ofRows
private theorem box12112_26_gram407_right_eq : splitChild? row12112Orientation.signs box12112_26_gram407_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram407_right := by decide +kernel

private def box12112_26_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram407_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729182713292867283b263658286328132))).map Grid.toRows)
private def box12112_26_gram408_run0 : Option (Grid 12) := box12112_26_gram408_run0Rows.map Grid.ofRows
private theorem box12112_26_gram408_run0_eq : (box12112_26_gram407_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729182713292867283b263658286328132)) = box12112_26_gram408_run0 := by decide +kernel

private theorem box12112_26_gram408_run : box12112_26_gram407_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729182713292867283b263658286328132) = box12112_26_gram408_run0 :=
  box12112_26_gram408_run0_eq

private def box12112_26_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram408_run0 0 0 2 3 (51501008842754) false).map Grid.toRows)
private def box12112_26_gram408_left : Option (Grid 12) := box12112_26_gram408_leftRows.map Grid.ofRows
private theorem box12112_26_gram408_left_eq : splitChild? row12112Orientation.signs box12112_26_gram408_run0 0 0 2 3 (51501008842754) false = box12112_26_gram408_left := by decide +kernel

private def box12112_26_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram408_run0 0 0 2 3 (51501008842754) true).map Grid.toRows)
private def box12112_26_gram408_right : Option (Grid 12) := box12112_26_gram408_rightRows.map Grid.ofRows
private theorem box12112_26_gram408_right_eq : splitChild? row12112Orientation.signs box12112_26_gram408_run0 0 0 2 3 (51501008842754) true = box12112_26_gram408_right := by decide +kernel

private def box12112_26_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram408_left.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b5636582538291825182b37286326532b13281327132513260322130))).map Grid.toRows)
private def box12112_26_gram409_run0 : Option (Grid 12) := box12112_26_gram409_run0Rows.map Grid.ofRows
private theorem box12112_26_gram409_run0_eq : (box12112_26_gram408_left.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b5636582538291825182b37286326532b13281327132513260322130)) = box12112_26_gram409_run0 := by decide +kernel

private theorem box12112_26_gram409_run : box12112_26_gram408_left.bind (run row12112Orientation.signs 19 0x621061b7b1a5a1947683b5636582538291825182b37286326532b13281327132513260322130) = box12112_26_gram409_run0 :=
  box12112_26_gram409_run0_eq

def box12112_26_gram409 : Tree 12 := .close 19 0x621061b7b1a5a1947683b5636582538291825182b37286326532b13281327132513260322130
private theorem box12112_26_gram409_checked : box12112_26_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram409_run (by decide +kernel)

private def box12112_26_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram408_right.bind (run row12112Orientation.signs 27 0xb1a5a194b5639182b372b172a9526532b13271325132a2519286a1947283956392635382918251829562936286326532513292712130))).map Grid.toRows)
private def box12112_26_gram410_run0 : Option (Grid 12) := box12112_26_gram410_run0Rows.map Grid.ofRows
private theorem box12112_26_gram410_run0_eq : (box12112_26_gram408_right.bind (run row12112Orientation.signs 27 0xb1a5a194b5639182b372b172a9526532b13271325132a2519286a1947283956392635382918251829562936286326532513292712130)) = box12112_26_gram410_run0 := by decide +kernel

private theorem box12112_26_gram410_run : box12112_26_gram408_right.bind (run row12112Orientation.signs 27 0xb1a5a194b5639182b372b172a9526532b13271325132a2519286a1947283956392635382918251829562936286326532513292712130) = box12112_26_gram410_run0 :=
  box12112_26_gram410_run0_eq

def box12112_26_gram410 : Tree 12 := .close 27 0xb1a5a194b5639182b372b172a9526532b13271325132a2519286a1947283956392635382918251829562936286326532513292712130
private theorem box12112_26_gram410_checked : box12112_26_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram410_run (by decide +kernel)

def box12112_26_gram408 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729182713292867283b263658286328132 2 3 (51501008842754) box12112_26_gram409 box12112_26_gram410
private theorem box12112_26_gram408_checked : box12112_26_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram407_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram408_run box12112_26_gram408_left_eq box12112_26_gram408_right_eq box12112_26_gram409_checked box12112_26_gram410_checked

private def box12112_26_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram407_right.bind (run row12112Orientation.signs 13 0x6194918484616194648040314310403143819182863281328032))).map Grid.toRows)
private def box12112_26_gram411_run0 : Option (Grid 12) := box12112_26_gram411_run0Rows.map Grid.ofRows
private theorem box12112_26_gram411_run0_eq : (box12112_26_gram407_right.bind (run row12112Orientation.signs 13 0x6194918484616194648040314310403143819182863281328032)) = box12112_26_gram411_run0 := by decide +kernel

private theorem box12112_26_gram411_run : box12112_26_gram407_right.bind (run row12112Orientation.signs 13 0x6194918484616194648040314310403143819182863281328032) = box12112_26_gram411_run0 :=
  box12112_26_gram411_run0_eq

def box12112_26_gram411 : Tree 12 := .close 13 0x6194918484616194648040314310403143819182863281328032
private theorem box12112_26_gram411_checked : box12112_26_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram411_run (by decide +kernel)

def box12112_26_gram407 : Tree 12 := .split 5 0xb376b165768361326032 2 8 (-106910469005981) box12112_26_gram408 box12112_26_gram411
private theorem box12112_26_gram407_checked : box12112_26_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram407_run box12112_26_gram407_left_eq box12112_26_gram407_right_eq box12112_26_gram408_checked box12112_26_gram411_checked

private def box12112_26_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram406_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_26_gram412_run0 : Option (Grid 12) := box12112_26_gram412_run0Rows.map Grid.ofRows
private theorem box12112_26_gram412_run0_eq : (box12112_26_gram406_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram412_run0 := by decide +kernel

private theorem box12112_26_gram412_run : box12112_26_gram406_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram412_run0 :=
  box12112_26_gram412_run0_eq

private def box12112_26_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram412_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram412_left : Option (Grid 12) := box12112_26_gram412_leftRows.map Grid.ofRows
private theorem box12112_26_gram412_left_eq : splitChild? row12112Orientation.signs box12112_26_gram412_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram412_left := by decide +kernel

private def box12112_26_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram412_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram412_right : Option (Grid 12) := box12112_26_gram412_rightRows.map Grid.ofRows
private theorem box12112_26_gram412_right_eq : splitChild? row12112Orientation.signs box12112_26_gram412_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram412_right := by decide +kernel

private theorem box12112_26_gram413_run : box12112_26_gram412_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram412_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram412_left

private def box12112_26_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram412_left 0 0 2 3 (51501008842754) false).map Grid.toRows)
private def box12112_26_gram413_left : Option (Grid 12) := box12112_26_gram413_leftRows.map Grid.ofRows
private theorem box12112_26_gram413_left_eq : splitChild? row12112Orientation.signs box12112_26_gram412_left 0 0 2 3 (51501008842754) false = box12112_26_gram413_left := by decide +kernel

private def box12112_26_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram412_left 0 0 2 3 (51501008842754) true).map Grid.toRows)
private def box12112_26_gram413_right : Option (Grid 12) := box12112_26_gram413_rightRows.map Grid.ofRows
private theorem box12112_26_gram413_right_eq : splitChild? row12112Orientation.signs box12112_26_gram412_left 0 0 2 3 (51501008842754) true = box12112_26_gram413_right := by decide +kernel

private def box12112_26_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram413_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_26_gram414_run0 : Option (Grid 12) := box12112_26_gram414_run0Rows.map Grid.ofRows
private theorem box12112_26_gram414_run0_eq : (box12112_26_gram413_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_26_gram414_run0 := by decide +kernel

private theorem box12112_26_gram414_run : box12112_26_gram413_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_26_gram414_run0 :=
  box12112_26_gram414_run0_eq

def box12112_26_gram414 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_26_gram414_checked : box12112_26_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram414_run (by decide +kernel)

private def box12112_26_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram413_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_26_gram415_run0 : Option (Grid 12) := box12112_26_gram415_run0Rows.map Grid.ofRows
private theorem box12112_26_gram415_run0_eq : (box12112_26_gram413_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_26_gram415_run0 := by decide +kernel

private theorem box12112_26_gram415_run : box12112_26_gram413_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_26_gram415_run0 :=
  box12112_26_gram415_run0_eq

def box12112_26_gram415 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_26_gram415_checked : box12112_26_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram413_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram415_run (by decide +kernel)

def box12112_26_gram413 : Tree 12 := .split 0 0x0 2 3 (51501008842754) box12112_26_gram414 box12112_26_gram415
private theorem box12112_26_gram413_checked : box12112_26_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram413_run box12112_26_gram413_left_eq box12112_26_gram413_right_eq box12112_26_gram414_checked box12112_26_gram415_checked

private def box12112_26_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram412_right.bind (run row12112Orientation.signs 15 0x619491848461619464808453403143104031438153829182863281328032))).map Grid.toRows)
private def box12112_26_gram416_run0 : Option (Grid 12) := box12112_26_gram416_run0Rows.map Grid.ofRows
private theorem box12112_26_gram416_run0_eq : (box12112_26_gram412_right.bind (run row12112Orientation.signs 15 0x619491848461619464808453403143104031438153829182863281328032)) = box12112_26_gram416_run0 := by decide +kernel

private theorem box12112_26_gram416_run : box12112_26_gram412_right.bind (run row12112Orientation.signs 15 0x619491848461619464808453403143104031438153829182863281328032) = box12112_26_gram416_run0 :=
  box12112_26_gram416_run0_eq

def box12112_26_gram416 : Tree 12 := .close 15 0x619491848461619464808453403143104031438153829182863281328032
private theorem box12112_26_gram416_checked : box12112_26_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram416_run (by decide +kernel)

def box12112_26_gram412 : Tree 12 := .split 1 0x6032 2 8 (-106910469005981) box12112_26_gram413 box12112_26_gram416
private theorem box12112_26_gram412_checked : box12112_26_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram406_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram412_run box12112_26_gram412_left_eq box12112_26_gram412_right_eq box12112_26_gram413_checked box12112_26_gram416_checked

def box12112_26_gram406 : Tree 12 := .split 5 0x81635162863261322130 3 6 (-38851725637556) box12112_26_gram407 box12112_26_gram412
private theorem box12112_26_gram406_checked : box12112_26_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram406_run box12112_26_gram406_left_eq box12112_26_gram406_right_eq box12112_26_gram407_checked box12112_26_gram412_checked

def box12112_26_gram404 : Tree 12 := .split 0 0x0 2 3 (43561436595945) box12112_26_gram405 box12112_26_gram406
private theorem box12112_26_gram404_checked : box12112_26_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram404_run box12112_26_gram404_left_eq box12112_26_gram404_right_eq box12112_26_gram405_checked box12112_26_gram406_checked

private def box12112_26_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram403_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_26_gram417_run0 : Option (Grid 12) := box12112_26_gram417_run0Rows.map Grid.ofRows
private theorem box12112_26_gram417_run0_eq : (box12112_26_gram403_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_26_gram417_run0 := by decide +kernel

private theorem box12112_26_gram417_run : box12112_26_gram403_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_26_gram417_run0 :=
  box12112_26_gram417_run0_eq

private def box12112_26_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram417_run0 0 0 2 3 (43561436595945) false).map Grid.toRows)
private def box12112_26_gram417_left : Option (Grid 12) := box12112_26_gram417_leftRows.map Grid.ofRows
private theorem box12112_26_gram417_left_eq : splitChild? row12112Orientation.signs box12112_26_gram417_run0 0 0 2 3 (43561436595945) false = box12112_26_gram417_left := by decide +kernel

private def box12112_26_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram417_run0 0 0 2 3 (43561436595945) true).map Grid.toRows)
private def box12112_26_gram417_right : Option (Grid 12) := box12112_26_gram417_rightRows.map Grid.ofRows
private theorem box12112_26_gram417_right_eq : splitChild? row12112Orientation.signs box12112_26_gram417_run0 0 0 2 3 (43561436595945) true = box12112_26_gram417_right := by decide +kernel

private def box12112_26_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram417_left.bind (run row12112Orientation.signs 18 0xb073b0636082b362703263b7b3877683b873b273b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_26_gram418_run0 : Option (Grid 12) := box12112_26_gram418_run0Rows.map Grid.ofRows
private theorem box12112_26_gram418_run0_eq : (box12112_26_gram417_left.bind (run row12112Orientation.signs 18 0xb073b0636082b362703263b7b3877683b873b273b863b372863263b7b276768372838632)) = box12112_26_gram418_run0 := by decide +kernel

private theorem box12112_26_gram418_run : box12112_26_gram417_left.bind (run row12112Orientation.signs 18 0xb073b0636082b362703263b7b3877683b873b273b863b372863263b7b276768372838632) = box12112_26_gram418_run0 :=
  box12112_26_gram418_run0_eq

def box12112_26_gram418 : Tree 12 := .close 18 0xb073b0636082b362703263b7b3877683b873b273b863b372863263b7b276768372838632
private theorem box12112_26_gram418_checked : box12112_26_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram418_run (by decide +kernel)

private def box12112_26_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram417_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_26_gram419_run0 : Option (Grid 12) := box12112_26_gram419_run0Rows.map Grid.ofRows
private theorem box12112_26_gram419_run0_eq : (box12112_26_gram417_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_26_gram419_run0 := by decide +kernel

private theorem box12112_26_gram419_run : box12112_26_gram417_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_26_gram419_run0 :=
  box12112_26_gram419_run0_eq

def box12112_26_gram419 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_26_gram419_checked : box12112_26_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram419_run (by decide +kernel)

def box12112_26_gram417 : Tree 12 := .split 3 0x863242858652 2 3 (43561436595945) box12112_26_gram418 box12112_26_gram419
private theorem box12112_26_gram417_checked : box12112_26_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram417_run box12112_26_gram417_left_eq box12112_26_gram417_right_eq box12112_26_gram418_checked box12112_26_gram419_checked

def box12112_26_gram403 : Tree 12 := .split 3 0x865265326130 2 8 (-95592158019745) box12112_26_gram404 box12112_26_gram417
private theorem box12112_26_gram403_checked : box12112_26_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram403_run box12112_26_gram403_left_eq box12112_26_gram403_right_eq box12112_26_gram404_checked box12112_26_gram417_checked

def box12112_26_gram385 : Tree 12 := .split 1 0x6032 3 6 (-50643487233730) box12112_26_gram386 box12112_26_gram403
theorem box12112_26_gram385_checked : box12112_26_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram385_run box12112_26_gram385_left_eq box12112_26_gram385_right_eq box12112_26_gram386_checked box12112_26_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

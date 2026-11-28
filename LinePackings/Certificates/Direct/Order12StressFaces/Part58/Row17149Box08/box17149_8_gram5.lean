module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

/-! # Gram checks for row 17149 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17149_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram4_left.bind (run row17149Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17149_8_gram5_run0 : Option (Grid 12) := box17149_8_gram5_run0Rows.map Grid.ofRows
private theorem box17149_8_gram5_run0_eq : (box17149_8_gram4_left.bind (run row17149Orientation.signs 1 0x9762)) = box17149_8_gram5_run0 := by decide +kernel

private theorem box17149_8_gram5_run : box17149_8_gram4_left.bind (run row17149Orientation.signs 1 0x9762) = box17149_8_gram5_run0 :=
  box17149_8_gram5_run0_eq

private def box17149_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram5_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box17149_8_gram5_left : Option (Grid 12) := box17149_8_gram5_leftRows.map Grid.ofRows
private theorem box17149_8_gram5_left_eq : splitChild? row17149Orientation.signs box17149_8_gram5_run0 0 0 4 5 (45341255885944) false = box17149_8_gram5_left := by decide +kernel

private def box17149_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram5_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box17149_8_gram5_right : Option (Grid 12) := box17149_8_gram5_rightRows.map Grid.ofRows
private theorem box17149_8_gram5_right_eq : splitChild? row17149Orientation.signs box17149_8_gram5_run0 0 0 4 5 (45341255885944) true = box17149_8_gram5_right := by decide +kernel

private def box17149_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram5_left.bind (run row17149Orientation.signs 2 0x86b2b254))).map Grid.toRows)
private def box17149_8_gram6_run0 : Option (Grid 12) := box17149_8_gram6_run0Rows.map Grid.ofRows
private theorem box17149_8_gram6_run0_eq : (box17149_8_gram5_left.bind (run row17149Orientation.signs 2 0x86b2b254)) = box17149_8_gram6_run0 := by decide +kernel

private theorem box17149_8_gram6_run : box17149_8_gram5_left.bind (run row17149Orientation.signs 2 0x86b2b254) = box17149_8_gram6_run0 :=
  box17149_8_gram6_run0_eq

private def box17149_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram6_run0 0 0 5 6 (142228880947115) false).map Grid.toRows)
private def box17149_8_gram6_left : Option (Grid 12) := box17149_8_gram6_leftRows.map Grid.ofRows
private theorem box17149_8_gram6_left_eq : splitChild? row17149Orientation.signs box17149_8_gram6_run0 0 0 5 6 (142228880947115) false = box17149_8_gram6_left := by decide +kernel

private def box17149_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram6_run0 0 0 5 6 (142228880947115) true).map Grid.toRows)
private def box17149_8_gram6_right : Option (Grid 12) := box17149_8_gram6_rightRows.map Grid.ofRows
private theorem box17149_8_gram6_right_eq : splitChild? row17149Orientation.signs box17149_8_gram6_run0 0 0 5 6 (142228880947115) true = box17149_8_gram6_right := by decide +kernel

private def box17149_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram6_left.bind (run row17149Orientation.signs 32 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364a05440724031431074a676a4705440724031431074a6706576a4407274a6706576a471a474a676a5a29576a4a564a56274a6a296509692655362506276526352))).map Grid.toRows)
private def box17149_8_gram7_run0 : Option (Grid 12) := box17149_8_gram7_run0Rows.map Grid.ofRows
private theorem box17149_8_gram7_run0_eq : (box17149_8_gram6_left.bind (run row17149Orientation.signs 32 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364a05440724031431074a676a4705440724031431074a6706576a4407274a6706576a471a474a676a5a29576a4a564a56274a6a296509692655362506276526352)) = box17149_8_gram7_run0 := by decide +kernel

private def box17149_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram7_run0.bind (run row17149Orientation.signs 32 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364))).map Grid.toRows)
private def box17149_8_gram7_run32 : Option (Grid 12) := box17149_8_gram7_run32Rows.map Grid.ofRows
private theorem box17149_8_gram7_run32_eq : (box17149_8_gram7_run0.bind (run row17149Orientation.signs 32 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364)) = box17149_8_gram7_run32 := by decide +kernel

private def box17149_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram7_run32.bind (run row17149Orientation.signs 1 0x30a1))).map Grid.toRows)
private def box17149_8_gram7_run64 : Option (Grid 12) := box17149_8_gram7_run64Rows.map Grid.ofRows
private theorem box17149_8_gram7_run64_eq : (box17149_8_gram7_run32.bind (run row17149Orientation.signs 1 0x30a1)) = box17149_8_gram7_run64 := by decide +kernel

private theorem box17149_8_gram7_run : box17149_8_gram6_left.bind (run row17149Orientation.signs 65 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364a05440724031431074a676a4705440724031431074a6706576a4407274a6706576a471a474a676a5a29576a4a564a56274a6a296509692655362506276526352) = box17149_8_gram7_run64 :=
  run_from_eq row17149Orientation.signs 32 33 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364a05440724031431074a676a4705440724031431074a6706576a4407274a6706576a471a474a676a5a29576a4a564a56274a6a296509692655362506276526352 box17149_8_gram7_run0_eq (run_from_eq row17149Orientation.signs 32 1 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364 box17149_8_gram7_run32_eq (box17149_8_gram7_run64_eq))

def box17149_8_gram7 : Tree 12 := .close 65 0x30a1a031a130a387a0727342a2818271a821214082717130321082a7a875a064a35471547342704285a17054407251425042403121404310321074a6a27676a4a364a05440724031431074a676a4705440724031431074a6706576a4407274a6706576a471a474a676a5a29576a4a564a56274a6a296509692655362506276526352
private theorem box17149_8_gram7_checked : box17149_8_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram7_run (by decide +kernel)

private def box17149_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram6_right.bind (run row17149Orientation.signs 32 0x5142403121404310403143104031431032107054407250424031214043107054407250424031431074a570544072a562754250424031431074a5a25470544072a56240314310a25470544072a562754274a5a2547054a56274a5a254a562a29650969265a5648562))).map Grid.toRows)
private def box17149_8_gram8_run0 : Option (Grid 12) := box17149_8_gram8_run0Rows.map Grid.ofRows
private theorem box17149_8_gram8_run0_eq : (box17149_8_gram6_right.bind (run row17149Orientation.signs 32 0x5142403121404310403143104031431032107054407250424031214043107054407250424031431074a570544072a562754250424031431074a5a25470544072a56240314310a25470544072a562754274a5a2547054a56274a5a254a562a29650969265a5648562)) = box17149_8_gram8_run0 := by decide +kernel

private def box17149_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram8_run0.bind (run row17149Orientation.signs 20 0x51424031214043104031431040314310321070544072504240312140431070544072504240314310))).map Grid.toRows)
private def box17149_8_gram8_run32 : Option (Grid 12) := box17149_8_gram8_run32Rows.map Grid.ofRows
private theorem box17149_8_gram8_run32_eq : (box17149_8_gram8_run0.bind (run row17149Orientation.signs 20 0x51424031214043104031431040314310321070544072504240312140431070544072504240314310)) = box17149_8_gram8_run32 := by decide +kernel

private theorem box17149_8_gram8_run : box17149_8_gram6_right.bind (run row17149Orientation.signs 52 0x5142403121404310403143104031431032107054407250424031214043107054407250424031431074a570544072a562754250424031431074a5a25470544072a56240314310a25470544072a562754274a5a2547054a56274a5a254a562a29650969265a5648562) = box17149_8_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 20 0x5142403121404310403143104031431032107054407250424031214043107054407250424031431074a570544072a562754250424031431074a5a25470544072a56240314310a25470544072a562754274a5a2547054a56274a5a254a562a29650969265a5648562 box17149_8_gram8_run0_eq (box17149_8_gram8_run32_eq)

private def box17149_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram8_run32 0 0 4 5 (33786145142018) false).map Grid.toRows)
private def box17149_8_gram8_left : Option (Grid 12) := box17149_8_gram8_leftRows.map Grid.ofRows
private theorem box17149_8_gram8_left_eq : splitChild? row17149Orientation.signs box17149_8_gram8_run32 0 0 4 5 (33786145142018) false = box17149_8_gram8_left := by decide +kernel

private def box17149_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram8_run32 0 0 4 5 (33786145142018) true).map Grid.toRows)
private def box17149_8_gram8_right : Option (Grid 12) := box17149_8_gram8_rightRows.map Grid.ofRows
private theorem box17149_8_gram8_right_eq : splitChild? row17149Orientation.signs box17149_8_gram8_run32 0 0 4 5 (33786145142018) true = box17149_8_gram8_right := by decide +kernel

private def box17149_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram8_left.bind (run row17149Orientation.signs 28 0x704242714031214071304310428774a54072a562754270428432a2818271713074a571a582b43274a564b254715475427342514270427130))).map Grid.toRows)
private def box17149_8_gram9_run0 : Option (Grid 12) := box17149_8_gram9_run0Rows.map Grid.ofRows
private theorem box17149_8_gram9_run0_eq : (box17149_8_gram8_left.bind (run row17149Orientation.signs 28 0x704242714031214071304310428774a54072a562754270428432a2818271713074a571a582b43274a564b254715475427342514270427130)) = box17149_8_gram9_run0 := by decide +kernel

private theorem box17149_8_gram9_run : box17149_8_gram8_left.bind (run row17149Orientation.signs 28 0x704242714031214071304310428774a54072a562754270428432a2818271713074a571a582b43274a564b254715475427342514270427130) = box17149_8_gram9_run0 :=
  box17149_8_gram9_run0_eq

def box17149_8_gram9 : Tree 12 := .close 28 0x704242714031214071304310428774a54072a562754270428432a2818271713074a571a582b43274a564b254715475427342514270427130
private theorem box17149_8_gram9_checked : box17149_8_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram9_run (by decide +kernel)

private def box17149_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram8_right.bind (run row17149Orientation.signs 32 0xa75475627642a5717130742051a9428774a571a5a5627542514270428432a28182712140713082a774a571a53274a564a2547154734251427042a8514031214071304310))).map Grid.toRows)
private def box17149_8_gram10_run0 : Option (Grid 12) := box17149_8_gram10_run0Rows.map Grid.ofRows
private theorem box17149_8_gram10_run0_eq : (box17149_8_gram8_right.bind (run row17149Orientation.signs 32 0xa75475627642a5717130742051a9428774a571a5a5627542514270428432a28182712140713082a774a571a53274a564a2547154734251427042a8514031214071304310)) = box17149_8_gram10_run0 := by decide +kernel

private def box17149_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram10_run0.bind (run row17149Orientation.signs 2 0xa7547562))).map Grid.toRows)
private def box17149_8_gram10_run32 : Option (Grid 12) := box17149_8_gram10_run32Rows.map Grid.ofRows
private theorem box17149_8_gram10_run32_eq : (box17149_8_gram10_run0.bind (run row17149Orientation.signs 2 0xa7547562)) = box17149_8_gram10_run32 := by decide +kernel

private theorem box17149_8_gram10_run : box17149_8_gram8_right.bind (run row17149Orientation.signs 34 0xa75475627642a5717130742051a9428774a571a5a5627542514270428432a28182712140713082a774a571a53274a564a2547154734251427042a8514031214071304310) = box17149_8_gram10_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0xa75475627642a5717130742051a9428774a571a5a5627542514270428432a28182712140713082a774a571a53274a564a2547154734251427042a8514031214071304310 box17149_8_gram10_run0_eq (box17149_8_gram10_run32_eq)

def box17149_8_gram10 : Tree 12 := .close 34 0xa75475627642a5717130742051a9428774a571a5a5627542514270428432a28182712140713082a774a571a53274a564a2547154734251427042a8514031214071304310
private theorem box17149_8_gram10_checked : box17149_8_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram10_run (by decide +kernel)

def box17149_8_gram8 : Tree 12 := .split 52 0x5142403121404310403143104031431032107054407250424031214043107054407250424031431074a570544072a562754250424031431074a5a25470544072a56240314310a25470544072a562754274a5a2547054a56274a5a254a562a29650969265a5648562 4 5 (33786145142018) box17149_8_gram9 box17149_8_gram10
private theorem box17149_8_gram8_checked : box17149_8_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram8_run box17149_8_gram8_left_eq box17149_8_gram8_right_eq box17149_8_gram9_checked box17149_8_gram10_checked

def box17149_8_gram6 : Tree 12 := .split 2 0x86b2b254 5 6 (142228880947115) box17149_8_gram7 box17149_8_gram8
private theorem box17149_8_gram6_checked : box17149_8_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram6_run box17149_8_gram6_left_eq box17149_8_gram6_right_eq box17149_8_gram7_checked box17149_8_gram8_checked

private theorem box17149_8_gram11_run : box17149_8_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_8_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_8_gram5_right

private def box17149_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram5_right 0 0 5 6 (142228880947115) false).map Grid.toRows)
private def box17149_8_gram11_left : Option (Grid 12) := box17149_8_gram11_leftRows.map Grid.ofRows
private theorem box17149_8_gram11_left_eq : splitChild? row17149Orientation.signs box17149_8_gram5_right 0 0 5 6 (142228880947115) false = box17149_8_gram11_left := by decide +kernel

private def box17149_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram5_right 0 0 5 6 (142228880947115) true).map Grid.toRows)
private def box17149_8_gram11_right : Option (Grid 12) := box17149_8_gram11_rightRows.map Grid.ofRows
private theorem box17149_8_gram11_right_eq : splitChild? row17149Orientation.signs box17149_8_gram5_right 0 0 5 6 (142228880947115) true = box17149_8_gram11_right := by decide +kernel

private def box17149_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram11_left.bind (run row17149Orientation.signs 32 0x74a6706576a440724031431074a6706576a474a676a440724031431074a6706576a474a676a4407274a6706576a474a676a474a676a474a676a474a6a2965096926550627652))).map Grid.toRows)
private def box17149_8_gram12_run0 : Option (Grid 12) := box17149_8_gram12_run0Rows.map Grid.ofRows
private theorem box17149_8_gram12_run0_eq : (box17149_8_gram11_left.bind (run row17149Orientation.signs 32 0x74a6706576a440724031431074a6706576a474a676a440724031431074a6706576a474a676a4407274a6706576a474a676a474a676a474a676a474a6a2965096926550627652)) = box17149_8_gram12_run0 := by decide +kernel

private def box17149_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram12_run0.bind (run row17149Orientation.signs 3 0x74a6706576a4))).map Grid.toRows)
private def box17149_8_gram12_run32 : Option (Grid 12) := box17149_8_gram12_run32Rows.map Grid.ofRows
private theorem box17149_8_gram12_run32_eq : (box17149_8_gram12_run0.bind (run row17149Orientation.signs 3 0x74a6706576a4)) = box17149_8_gram12_run32 := by decide +kernel

private theorem box17149_8_gram12_run : box17149_8_gram11_left.bind (run row17149Orientation.signs 35 0x74a6706576a440724031431074a6706576a474a676a440724031431074a6706576a474a676a4407274a6706576a474a676a474a676a474a676a474a6a2965096926550627652) = box17149_8_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0x74a6706576a440724031431074a6706576a474a676a440724031431074a6706576a474a676a4407274a6706576a474a676a474a676a474a676a474a6a2965096926550627652 box17149_8_gram12_run0_eq (box17149_8_gram12_run32_eq)

private def box17149_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram12_run32 0 0 4 5 (56896366629870) false).map Grid.toRows)
private def box17149_8_gram12_left : Option (Grid 12) := box17149_8_gram12_leftRows.map Grid.ofRows
private theorem box17149_8_gram12_left_eq : splitChild? row17149Orientation.signs box17149_8_gram12_run32 0 0 4 5 (56896366629870) false = box17149_8_gram12_left := by decide +kernel

private def box17149_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram12_run32 0 0 4 5 (56896366629870) true).map Grid.toRows)
private def box17149_8_gram12_right : Option (Grid 12) := box17149_8_gram12_rightRows.map Grid.ofRows
private theorem box17149_8_gram12_right_eq : splitChild? row17149Orientation.signs box17149_8_gram12_run32 0 0 4 5 (56896366629870) true = box17149_8_gram12_right := by decide +kernel

private def box17149_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram12_left.bind (run row17149Orientation.signs 32 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b754705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407240314310))).map Grid.toRows)
private def box17149_8_gram13_run0 : Option (Grid 12) := box17149_8_gram13_run0Rows.map Grid.ofRows
private theorem box17149_8_gram13_run0_eq : (box17149_8_gram12_left.bind (run row17149Orientation.signs 32 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b754705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407240314310)) = box17149_8_gram13_run0 := by decide +kernel

private def box17149_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram13_run0.bind (run row17149Orientation.signs 32 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b75470544072))).map Grid.toRows)
private def box17149_8_gram13_run32 : Option (Grid 12) := box17149_8_gram13_run32Rows.map Grid.ofRows
private theorem box17149_8_gram13_run32_eq : (box17149_8_gram13_run0.bind (run row17149Orientation.signs 32 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b75470544072)) = box17149_8_gram13_run32 := by decide +kernel

private def box17149_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram13_run32.bind (run row17149Orientation.signs 6 0x705440724031431074a676a4))).map Grid.toRows)
private def box17149_8_gram13_run64 : Option (Grid 12) := box17149_8_gram13_run64Rows.map Grid.ofRows
private theorem box17149_8_gram13_run64_eq : (box17149_8_gram13_run32.bind (run row17149Orientation.signs 6 0x705440724031431074a676a4)) = box17149_8_gram13_run64 := by decide +kernel

private theorem box17149_8_gram13_run : box17149_8_gram12_left.bind (run row17149Orientation.signs 70 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b754705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407240314310) = box17149_8_gram13_run64 :=
  run_from_eq row17149Orientation.signs 32 38 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b754705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407240314310 box17149_8_gram13_run0_eq (run_from_eq row17149Orientation.signs 32 6 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b75470544072 box17149_8_gram13_run32_eq (box17149_8_gram13_run64_eq))

private def box17149_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram13_run64 0 0 5 6 (131414893388150) false).map Grid.toRows)
private def box17149_8_gram13_left : Option (Grid 12) := box17149_8_gram13_leftRows.map Grid.ofRows
private theorem box17149_8_gram13_left_eq : splitChild? row17149Orientation.signs box17149_8_gram13_run64 0 0 5 6 (131414893388150) false = box17149_8_gram13_left := by decide +kernel

private def box17149_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram13_run64 0 0 5 6 (131414893388150) true).map Grid.toRows)
private def box17149_8_gram13_right : Option (Grid 12) := box17149_8_gram13_rightRows.map Grid.ofRows
private theorem box17149_8_gram13_right_eq : splitChild? row17149Orientation.signs box17149_8_gram13_run64 0 0 5 6 (131414893388150) true = box17149_8_gram13_right := by decide +kernel

private def box17149_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram13_left.bind (run row17149Orientation.signs 30 0x4271742121407130731074a571a57065a5b476a4ba54a154715440727542734251425042403132902140431074a54265a5644072a562506240314310))).map Grid.toRows)
private def box17149_8_gram14_run0 : Option (Grid 12) := box17149_8_gram14_run0Rows.map Grid.ofRows
private theorem box17149_8_gram14_run0_eq : (box17149_8_gram13_left.bind (run row17149Orientation.signs 30 0x4271742121407130731074a571a57065a5b476a4ba54a154715440727542734251425042403132902140431074a54265a5644072a562506240314310)) = box17149_8_gram14_run0 := by decide +kernel

private theorem box17149_8_gram14_run : box17149_8_gram13_left.bind (run row17149Orientation.signs 30 0x4271742121407130731074a571a57065a5b476a4ba54a154715440727542734251425042403132902140431074a54265a5644072a562506240314310) = box17149_8_gram14_run0 :=
  box17149_8_gram14_run0_eq

def box17149_8_gram14 : Tree 12 := .close 30 0x4271742121407130731074a571a57065a5b476a4ba54a154715440727542734251425042403132902140431074a54265a5644072a562506240314310
private theorem box17149_8_gram14_checked : box17149_8_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram14_run (by decide +kernel)

private def box17149_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram13_right.bind (run row17149Orientation.signs 29 0x4031437073407420431074a5407275627542734270424031431042a6a27676a47054407274a5a295a5647054a562329074a5a2959265a564a562))).map Grid.toRows)
private def box17149_8_gram15_run0 : Option (Grid 12) := box17149_8_gram15_run0Rows.map Grid.ofRows
private theorem box17149_8_gram15_run0_eq : (box17149_8_gram13_right.bind (run row17149Orientation.signs 29 0x4031437073407420431074a5407275627542734270424031431042a6a27676a47054407274a5a295a5647054a562329074a5a2959265a564a562)) = box17149_8_gram15_run0 := by decide +kernel

private theorem box17149_8_gram15_run : box17149_8_gram13_right.bind (run row17149Orientation.signs 29 0x4031437073407420431074a5407275627542734270424031431042a6a27676a47054407274a5a295a5647054a562329074a5a2959265a564a562) = box17149_8_gram15_run0 :=
  box17149_8_gram15_run0_eq

def box17149_8_gram15 : Tree 12 := .close 29 0x4031437073407420431074a5407275627542734270424031431042a6a27676a47054407274a5a295a5647054a562329074a5a2959265a564a562
private theorem box17149_8_gram15_checked : box17149_8_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram15_run (by decide +kernel)

def box17149_8_gram13 : Tree 12 := .split 70 0x705440724031431074a676a4705440724031431074a676a4705440724031431074a671b476a4705440724031431074a676a47054407240314310705440724031431074a676a4b754705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a4705440724031431074a676a47054407240314310 5 6 (131414893388150) box17149_8_gram14 box17149_8_gram15
private theorem box17149_8_gram13_checked : box17149_8_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram13_run box17149_8_gram13_left_eq box17149_8_gram13_right_eq box17149_8_gram14_checked box17149_8_gram15_checked

private def box17149_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram12_right.bind (run row17149Orientation.signs 32 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407240314310705440724031431074a676a470544031431074a6946576a4a56440314310))).map Grid.toRows)
private def box17149_8_gram16_run0 : Option (Grid 12) := box17149_8_gram16_run0Rows.map Grid.ofRows
private theorem box17149_8_gram16_run0_eq : (box17149_8_gram12_right.bind (run row17149Orientation.signs 32 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407240314310705440724031431074a676a470544031431074a6946576a4a56440314310)) = box17149_8_gram16_run0 := by decide +kernel

private def box17149_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram16_run0.bind (run row17149Orientation.signs 32 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a4705440724031))).map Grid.toRows)
private def box17149_8_gram16_run32 : Option (Grid 12) := box17149_8_gram16_run32Rows.map Grid.ofRows
private theorem box17149_8_gram16_run32_eq : (box17149_8_gram16_run0.bind (run row17149Orientation.signs 32 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a4705440724031)) = box17149_8_gram16_run32 := by decide +kernel

private theorem box17149_8_gram16_run : box17149_8_gram12_right.bind (run row17149Orientation.signs 64 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407240314310705440724031431074a676a470544031431074a6946576a4a56440314310) = box17149_8_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 32 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407240314310705440724031431074a676a470544031431074a6946576a4a56440314310 box17149_8_gram16_run0_eq (box17149_8_gram16_run32_eq)

private def box17149_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram16_run32 0 0 5 6 (131414893388150) false).map Grid.toRows)
private def box17149_8_gram16_left : Option (Grid 12) := box17149_8_gram16_leftRows.map Grid.ofRows
private theorem box17149_8_gram16_left_eq : splitChild? row17149Orientation.signs box17149_8_gram16_run32 0 0 5 6 (131414893388150) false = box17149_8_gram16_left := by decide +kernel

private def box17149_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram16_run32 0 0 5 6 (131414893388150) true).map Grid.toRows)
private def box17149_8_gram16_right : Option (Grid 12) := box17149_8_gram16_rightRows.map Grid.ofRows
private theorem box17149_8_gram16_right_eq : splitChild? row17149Orientation.signs box17149_8_gram16_run32 0 0 5 6 (131414893388150) true = box17149_8_gram16_right := by decide +kernel

private def box17149_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram16_left.bind (run row17149Orientation.signs 32 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4a094a564a254b054a0724072a562b0424031431074a6507676a471a4b254a2544072a56240313290431074a65096a29592654265706576a44072765240314310))).map Grid.toRows)
private def box17149_8_gram17_run0 : Option (Grid 12) := box17149_8_gram17_run0Rows.map Grid.ofRows
private theorem box17149_8_gram17_run0_eq : (box17149_8_gram16_left.bind (run row17149Orientation.signs 32 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4a094a564a254b054a0724072a562b0424031431074a6507676a471a4b254a2544072a56240313290431074a65096a29592654265706576a44072765240314310)) = box17149_8_gram17_run0 := by decide +kernel

private def box17149_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram17_run0.bind (run row17149Orientation.signs 32 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4))).map Grid.toRows)
private def box17149_8_gram17_run32 : Option (Grid 12) := box17149_8_gram17_run32Rows.map Grid.ofRows
private theorem box17149_8_gram17_run32_eq : (box17149_8_gram17_run0.bind (run row17149Orientation.signs 32 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4)) = box17149_8_gram17_run32 := by decide +kernel

private def box17149_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram17_run32.bind (run row17149Orientation.signs 2 0xa1858175))).map Grid.toRows)
private def box17149_8_gram17_run64 : Option (Grid 12) := box17149_8_gram17_run64Rows.map Grid.ofRows
private theorem box17149_8_gram17_run64_eq : (box17149_8_gram17_run32.bind (run row17149Orientation.signs 2 0xa1858175)) = box17149_8_gram17_run64 := by decide +kernel

private theorem box17149_8_gram17_run : box17149_8_gram16_left.bind (run row17149Orientation.signs 66 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4a094a564a254b054a0724072a562b0424031431074a6507676a471a4b254a2544072a56240313290431074a65096a29592654265706576a44072765240314310) = box17149_8_gram17_run64 :=
  run_from_eq row17149Orientation.signs 32 34 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4a094a564a254b054a0724072a562b0424031431074a6507676a471a4b254a2544072a56240313290431074a65096a29592654265706576a44072765240314310 box17149_8_gram17_run0_eq (run_from_eq row17149Orientation.signs 32 2 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4 box17149_8_gram17_run32_eq (box17149_8_gram17_run64_eq))

def box17149_8_gram17 : Tree 12 := .close 66 0xa185817585b451b4517484b2b182843285a18271324021407130431042a674a571a5a265a5b43274a2544072ba627342514270424031ba602140431074a5a295706576a4a094a564a254b054a0724072a562b0424031431074a6507676a471a4b254a2544072a56240313290431074a65096a29592654265706576a44072765240314310
private theorem box17149_8_gram17_checked : box17149_8_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram17_run (by decide +kernel)

private def box17149_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram16_right.bind (run row17149Orientation.signs 32 0xa310a097a387a874a06497439043a07260529742734284328271403132407120431082a7507676a4a87432747154407273425142403194602140431074a571b4705484b24072a5623290429674a5a295946592657065a564b754a562))).map Grid.toRows)
private def box17149_8_gram18_run0 : Option (Grid 12) := box17149_8_gram18_run0Rows.map Grid.ofRows
private theorem box17149_8_gram18_run0_eq : (box17149_8_gram16_right.bind (run row17149Orientation.signs 32 0xa310a097a387a874a06497439043a07260529742734284328271403132407120431082a7507676a4a87432747154407273425142403194602140431074a571b4705484b24072a5623290429674a5a295946592657065a564b754a562)) = box17149_8_gram18_run0 := by decide +kernel

private def box17149_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram18_run0.bind (run row17149Orientation.signs 14 0xa310a097a387a874a06497439043a072605297427342843282714031))).map Grid.toRows)
private def box17149_8_gram18_run32 : Option (Grid 12) := box17149_8_gram18_run32Rows.map Grid.ofRows
private theorem box17149_8_gram18_run32_eq : (box17149_8_gram18_run0.bind (run row17149Orientation.signs 14 0xa310a097a387a874a06497439043a072605297427342843282714031)) = box17149_8_gram18_run32 := by decide +kernel

private theorem box17149_8_gram18_run : box17149_8_gram16_right.bind (run row17149Orientation.signs 46 0xa310a097a387a874a06497439043a07260529742734284328271403132407120431082a7507676a4a87432747154407273425142403194602140431074a571b4705484b24072a5623290429674a5a295946592657065a564b754a562) = box17149_8_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 14 0xa310a097a387a874a06497439043a07260529742734284328271403132407120431082a7507676a4a87432747154407273425142403194602140431074a571b4705484b24072a5623290429674a5a295946592657065a564b754a562 box17149_8_gram18_run0_eq (box17149_8_gram18_run32_eq)

def box17149_8_gram18 : Tree 12 := .close 46 0xa310a097a387a874a06497439043a07260529742734284328271403132407120431082a7507676a4a87432747154407273425142403194602140431074a571b4705484b24072a5623290429674a5a295946592657065a564b754a562
private theorem box17149_8_gram18_checked : box17149_8_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram18_run (by decide +kernel)

def box17149_8_gram16 : Tree 12 := .split 64 0x74a6705440724031431076a4a294705440724031431074a676a4705440724031431074a6705440724031431076a4705440724031431074a676a47054407240314310705440724031431074a676a4705440724031431074a676a47054407240314310705440724031431074a676a470544031431074a6946576a4a56440314310 5 6 (131414893388150) box17149_8_gram17 box17149_8_gram18
private theorem box17149_8_gram16_checked : box17149_8_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram16_run box17149_8_gram16_left_eq box17149_8_gram16_right_eq box17149_8_gram17_checked box17149_8_gram18_checked

def box17149_8_gram12 : Tree 12 := .split 35 0x74a6706576a440724031431074a6706576a474a676a440724031431074a6706576a474a676a4407274a6706576a474a676a474a676a474a676a474a6a2965096926550627652 4 5 (56896366629870) box17149_8_gram13 box17149_8_gram16
private theorem box17149_8_gram12_checked : box17149_8_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram12_run box17149_8_gram12_left_eq box17149_8_gram12_right_eq box17149_8_gram13_checked box17149_8_gram16_checked

private def box17149_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram11_right.bind (run row17149Orientation.signs 32 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310705440724031431074a5a29470544072a562403194604310a294705440724021946021407054407274a57054a56274a5a294a5629462a296509694659265a564))).map Grid.toRows)
private def box17149_8_gram19_run0 : Option (Grid 12) := box17149_8_gram19_run0Rows.map Grid.ofRows
private theorem box17149_8_gram19_run0_eq : (box17149_8_gram11_right.bind (run row17149Orientation.signs 32 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310705440724031431074a5a29470544072a562403194604310a294705440724021946021407054407274a57054a56274a5a294a5629462a296509694659265a564)) = box17149_8_gram19_run0 := by decide +kernel

private def box17149_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram19_run0.bind (run row17149Orientation.signs 32 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310))).map Grid.toRows)
private def box17149_8_gram19_run32 : Option (Grid 12) := box17149_8_gram19_run32Rows.map Grid.ofRows
private theorem box17149_8_gram19_run32_eq : (box17149_8_gram19_run0.bind (run row17149Orientation.signs 32 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310)) = box17149_8_gram19_run32 := by decide +kernel

private def box17149_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram19_run32.bind (run row17149Orientation.signs 8 0x74a5a29470544072a562403194604310))).map Grid.toRows)
private def box17149_8_gram19_run64 : Option (Grid 12) := box17149_8_gram19_run64Rows.map Grid.ofRows
private theorem box17149_8_gram19_run64_eq : (box17149_8_gram19_run32.bind (run row17149Orientation.signs 8 0x74a5a29470544072a562403194604310)) = box17149_8_gram19_run64 := by decide +kernel

private theorem box17149_8_gram19_run : box17149_8_gram11_right.bind (run row17149Orientation.signs 72 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310705440724031431074a5a29470544072a562403194604310a294705440724021946021407054407274a57054a56274a5a294a5629462a296509694659265a564) = box17149_8_gram19_run64 :=
  run_from_eq row17149Orientation.signs 32 40 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310705440724031431074a5a29470544072a562403194604310a294705440724021946021407054407274a57054a56274a5a294a5629462a296509694659265a564 box17149_8_gram19_run0_eq (run_from_eq row17149Orientation.signs 32 8 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310 box17149_8_gram19_run32_eq (box17149_8_gram19_run64_eq))

private def box17149_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram19_run64 0 0 4 5 (56896366629870) false).map Grid.toRows)
private def box17149_8_gram19_left : Option (Grid 12) := box17149_8_gram19_leftRows.map Grid.ofRows
private theorem box17149_8_gram19_left_eq : splitChild? row17149Orientation.signs box17149_8_gram19_run64 0 0 4 5 (56896366629870) false = box17149_8_gram19_left := by decide +kernel

private def box17149_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram19_run64 0 0 4 5 (56896366629870) true).map Grid.toRows)
private def box17149_8_gram19_right : Option (Grid 12) := box17149_8_gram19_rightRows.map Grid.ofRows
private theorem box17149_8_gram19_right_eq : splitChild? row17149Orientation.signs box17149_8_gram19_run64 0 0 4 5 (56896366629870) true = box17149_8_gram19_right := by decide +kernel

private def box17149_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram19_left.bind (run row17149Orientation.signs 30 0x403143707340731043107154407251427042403121407130431074a570544072a5627342504240314310321074a5a25470544072a56274a5a295a564))).map Grid.toRows)
private def box17149_8_gram20_run0 : Option (Grid 12) := box17149_8_gram20_run0Rows.map Grid.ofRows
private theorem box17149_8_gram20_run0_eq : (box17149_8_gram19_left.bind (run row17149Orientation.signs 30 0x403143707340731043107154407251427042403121407130431074a570544072a5627342504240314310321074a5a25470544072a56274a5a295a564)) = box17149_8_gram20_run0 := by decide +kernel

private theorem box17149_8_gram20_run : box17149_8_gram19_left.bind (run row17149Orientation.signs 30 0x403143707340731043107154407251427042403121407130431074a570544072a5627342504240314310321074a5a25470544072a56274a5a295a564) = box17149_8_gram20_run0 :=
  box17149_8_gram20_run0_eq

def box17149_8_gram20 : Tree 12 := .close 30 0x403143707340731043107154407251427042403121407130431074a570544072a5627342504240314310321074a5a25470544072a56274a5a295a564
private theorem box17149_8_gram20_checked : box17149_8_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram20_run (by decide +kernel)

private def box17149_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram19_right.bind (run row17149Orientation.signs 32 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432403194604310321082a774a5a8b45064ba54a254705484b24072ba62a562403121404310429674a5a2959465ba64a564b654b25470544072a562a34140314310))).map Grid.toRows)
private def box17149_8_gram21_run0 : Option (Grid 12) := box17149_8_gram21_run0Rows.map Grid.ofRows
private theorem box17149_8_gram21_run0_eq : (box17149_8_gram19_right.bind (run row17149Orientation.signs 32 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432403194604310321082a774a5a8b45064ba54a254705484b24072ba62a562403121404310429674a5a2959465ba64a564b654b25470544072a562a34140314310)) = box17149_8_gram21_run0 := by decide +kernel

private def box17149_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram21_run0.bind (run row17149Orientation.signs 18 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432))).map Grid.toRows)
private def box17149_8_gram21_run32 : Option (Grid 12) := box17149_8_gram21_run32Rows.map Grid.ofRows
private theorem box17149_8_gram21_run32_eq : (box17149_8_gram21_run0.bind (run row17149Orientation.signs 18 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432)) = box17149_8_gram21_run32 := by decide +kernel

private theorem box17149_8_gram21_run : box17149_8_gram19_right.bind (run row17149Orientation.signs 50 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432403194604310321082a774a5a8b45064ba54a254705484b24072ba62a562403121404310429674a5a2959465ba64a564b654b25470544072a562a34140314310) = box17149_8_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 18 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432403194604310321082a774a5a8b45064ba54a254705484b24072ba62a562403121404310429674a5a2959465ba64a564b654b25470544072a562a34140314310 box17149_8_gram21_run0_eq (box17149_8_gram21_run32_eq)

def box17149_8_gram21 : Tree 12 := .close 50 0xa130a310a097a387a8b470949074a064ba54a05497434072a56260529742734250428432403194604310321082a774a5a8b45064ba54a254705484b24072ba62a562403121404310429674a5a2959465ba64a564b654b25470544072a562a34140314310
private theorem box17149_8_gram21_checked : box17149_8_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram21_run (by decide +kernel)

def box17149_8_gram19 : Tree 12 := .split 72 0x74a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a56240319460431074a5a29470544072a562403194604310705440724031431074a5a29470544072a562403194604310a294705440724021946021407054407274a57054a56274a5a294a5629462a296509694659265a564 4 5 (56896366629870) box17149_8_gram20 box17149_8_gram21
private theorem box17149_8_gram19_checked : box17149_8_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram19_run box17149_8_gram19_left_eq box17149_8_gram19_right_eq box17149_8_gram20_checked box17149_8_gram21_checked

def box17149_8_gram11 : Tree 12 := .split 0 0x0 5 6 (142228880947115) box17149_8_gram12 box17149_8_gram19
private theorem box17149_8_gram11_checked : box17149_8_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram11_run box17149_8_gram11_left_eq box17149_8_gram11_right_eq box17149_8_gram12_checked box17149_8_gram19_checked

def box17149_8_gram5 : Tree 12 := .split 1 0x9762 4 5 (45341255885944) box17149_8_gram6 box17149_8_gram11
theorem box17149_8_gram5_checked : box17149_8_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram5_run box17149_8_gram5_left_eq box17149_8_gram5_right_eq box17149_8_gram6_checked box17149_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

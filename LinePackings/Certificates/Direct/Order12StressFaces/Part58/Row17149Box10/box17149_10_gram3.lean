module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10.Bounds

/-! # Gram checks for row 17149 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_10_gram3_run : box17149_10_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram1_right

private def box17149_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram1_right 0 0 4 5 (70267208676881) false).map Grid.toRows)
private def box17149_10_gram3_left : Option (Grid 12) := box17149_10_gram3_leftRows.map Grid.ofRows
private theorem box17149_10_gram3_left_eq : splitChild? row17149Orientation.signs box17149_10_gram1_right 0 0 4 5 (70267208676881) false = box17149_10_gram3_left := by decide +kernel

private def box17149_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram1_right 0 0 4 5 (70267208676881) true).map Grid.toRows)
private def box17149_10_gram3_right : Option (Grid 12) := box17149_10_gram3_rightRows.map Grid.ofRows
private theorem box17149_10_gram3_right_eq : splitChild? row17149Orientation.signs box17149_10_gram1_right 0 0 4 5 (70267208676881) true = box17149_10_gram3_right := by decide +kernel

private theorem box17149_10_gram4_run : box17149_10_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram3_left

private def box17149_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram3_left 0 0 5 6 (163916056518383) false).map Grid.toRows)
private def box17149_10_gram4_left : Option (Grid 12) := box17149_10_gram4_leftRows.map Grid.ofRows
private theorem box17149_10_gram4_left_eq : splitChild? row17149Orientation.signs box17149_10_gram3_left 0 0 5 6 (163916056518383) false = box17149_10_gram4_left := by decide +kernel

private def box17149_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram3_left 0 0 5 6 (163916056518383) true).map Grid.toRows)
private def box17149_10_gram4_right : Option (Grid 12) := box17149_10_gram4_rightRows.map Grid.ofRows
private theorem box17149_10_gram4_right_eq : splitChild? row17149Orientation.signs box17149_10_gram3_left 0 0 5 6 (163916056518383) true = box17149_10_gram4_right := by decide +kernel

private theorem box17149_10_gram5_run : box17149_10_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram4_left

private def box17149_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram4_left 0 0 4 5 (47336463770565) false).map Grid.toRows)
private def box17149_10_gram5_left : Option (Grid 12) := box17149_10_gram5_leftRows.map Grid.ofRows
private theorem box17149_10_gram5_left_eq : splitChild? row17149Orientation.signs box17149_10_gram4_left 0 0 4 5 (47336463770565) false = box17149_10_gram5_left := by decide +kernel

private def box17149_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram4_left 0 0 4 5 (47336463770565) true).map Grid.toRows)
private def box17149_10_gram5_right : Option (Grid 12) := box17149_10_gram5_rightRows.map Grid.ofRows
private theorem box17149_10_gram5_right_eq : splitChild? row17149Orientation.signs box17149_10_gram4_left 0 0 4 5 (47336463770565) true = box17149_10_gram5_right := by decide +kernel

private theorem box17149_10_gram6_run : box17149_10_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram5_left

private def box17149_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram5_left 0 0 5 6 (143111761267687) false).map Grid.toRows)
private def box17149_10_gram6_left : Option (Grid 12) := box17149_10_gram6_leftRows.map Grid.ofRows
private theorem box17149_10_gram6_left_eq : splitChild? row17149Orientation.signs box17149_10_gram5_left 0 0 5 6 (143111761267687) false = box17149_10_gram6_left := by decide +kernel

private def box17149_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram5_left 0 0 5 6 (143111761267687) true).map Grid.toRows)
private def box17149_10_gram6_right : Option (Grid 12) := box17149_10_gram6_rightRows.map Grid.ofRows
private theorem box17149_10_gram6_right_eq : splitChild? row17149Orientation.signs box17149_10_gram5_left 0 0 5 6 (143111761267687) true = box17149_10_gram6_right := by decide +kernel

private def box17149_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram6_left.bind (run row17149Orientation.signs 15 0x407274a6706576a474a676a474a676a4a56274a6a2965096926550627652))).map Grid.toRows)
private def box17149_10_gram7_run0 : Option (Grid 12) := box17149_10_gram7_run0Rows.map Grid.ofRows
private theorem box17149_10_gram7_run0_eq : (box17149_10_gram6_left.bind (run row17149Orientation.signs 15 0x407274a6706576a474a676a474a676a4a56274a6a2965096926550627652)) = box17149_10_gram7_run0 := by decide +kernel

private theorem box17149_10_gram7_run : box17149_10_gram6_left.bind (run row17149Orientation.signs 15 0x407274a6706576a474a676a474a676a4a56274a6a2965096926550627652) = box17149_10_gram7_run0 :=
  box17149_10_gram7_run0_eq

private def box17149_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram7_run0 0 0 4 5 (35871091317407) false).map Grid.toRows)
private def box17149_10_gram7_left : Option (Grid 12) := box17149_10_gram7_leftRows.map Grid.ofRows
private theorem box17149_10_gram7_left_eq : splitChild? row17149Orientation.signs box17149_10_gram7_run0 0 0 4 5 (35871091317407) false = box17149_10_gram7_left := by decide +kernel

private def box17149_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram7_run0 0 0 4 5 (35871091317407) true).map Grid.toRows)
private def box17149_10_gram7_right : Option (Grid 12) := box17149_10_gram7_rightRows.map Grid.ofRows
private theorem box17149_10_gram7_right_eq : splitChild? row17149Orientation.signs box17149_10_gram7_run0 0 0 4 5 (35871091317407) true = box17149_10_gram7_right := by decide +kernel

private def box17149_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram7_left.bind (run row17149Orientation.signs 27 0x50745064607240727562754270424031431074a676a476547054407275424031431074a6429676a59465706576a4a564945240314310))).map Grid.toRows)
private def box17149_10_gram8_run0 : Option (Grid 12) := box17149_10_gram8_run0Rows.map Grid.ofRows
private theorem box17149_10_gram8_run0_eq : (box17149_10_gram7_left.bind (run row17149Orientation.signs 27 0x50745064607240727562754270424031431074a676a476547054407275424031431074a6429676a59465706576a4a564945240314310)) = box17149_10_gram8_run0 := by decide +kernel

private theorem box17149_10_gram8_run : box17149_10_gram7_left.bind (run row17149Orientation.signs 27 0x50745064607240727562754270424031431074a676a476547054407275424031431074a6429676a59465706576a4a564945240314310) = box17149_10_gram8_run0 :=
  box17149_10_gram8_run0_eq

def box17149_10_gram8 : Tree 12 := .close 27 0x50745064607240727562754270424031431074a676a476547054407275424031431074a6429676a59465706576a4a564945240314310
private theorem box17149_10_gram8_checked : box17149_10_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram8_run (by decide +kernel)

private def box17149_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram7_right.bind (run row17149Orientation.signs 6 0x74a640314310706576a49452))).map Grid.toRows)
private def box17149_10_gram9_run0 : Option (Grid 12) := box17149_10_gram9_run0Rows.map Grid.ofRows
private theorem box17149_10_gram9_run0_eq : (box17149_10_gram7_right.bind (run row17149Orientation.signs 6 0x74a640314310706576a49452)) = box17149_10_gram9_run0 := by decide +kernel

private theorem box17149_10_gram9_run : box17149_10_gram7_right.bind (run row17149Orientation.signs 6 0x74a640314310706576a49452) = box17149_10_gram9_run0 :=
  box17149_10_gram9_run0_eq

private def box17149_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram9_run0 0 0 5 6 (132709613642339) false).map Grid.toRows)
private def box17149_10_gram9_left : Option (Grid 12) := box17149_10_gram9_leftRows.map Grid.ofRows
private theorem box17149_10_gram9_left_eq : splitChild? row17149Orientation.signs box17149_10_gram9_run0 0 0 5 6 (132709613642339) false = box17149_10_gram9_left := by decide +kernel

private def box17149_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram9_run0 0 0 5 6 (132709613642339) true).map Grid.toRows)
private def box17149_10_gram9_right : Option (Grid 12) := box17149_10_gram9_rightRows.map Grid.ofRows
private theorem box17149_10_gram9_right_eq : splitChild? row17149Orientation.signs box17149_10_gram9_run0 0 0 5 6 (132709613642339) true = box17149_10_gram9_right := by decide +kernel

private def box17149_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram9_left.bind (run row17149Orientation.signs 32 0x742121407130731074a6706576a476547154407260527542734251425042403132902140431074a6429676a594659265706571b476a4a564b754407240314310))).map Grid.toRows)
private def box17149_10_gram10_run0 : Option (Grid 12) := box17149_10_gram10_run0Rows.map Grid.ofRows
private theorem box17149_10_gram10_run0_eq : (box17149_10_gram9_left.bind (run row17149Orientation.signs 32 0x742121407130731074a6706576a476547154407260527542734251425042403132902140431074a6429676a594659265706571b476a4a564b754407240314310)) = box17149_10_gram10_run0 := by decide +kernel

private theorem box17149_10_gram10_run : box17149_10_gram9_left.bind (run row17149Orientation.signs 32 0x742121407130731074a6706576a476547154407260527542734251425042403132902140431074a6429676a594659265706571b476a4a564b754407240314310) = box17149_10_gram10_run0 :=
  box17149_10_gram10_run0_eq

def box17149_10_gram10 : Tree 12 := .close 32 0x742121407130731074a6706576a476547154407260527542734251425042403132902140431074a6429676a594659265706571b476a4a564b754407240314310
private theorem box17149_10_gram10_checked : box17149_10_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram10_run (by decide +kernel)

private def box17149_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram9_right.bind (run row17149Orientation.signs 32 0xa310a387a0647354a154a054a07240726052754251424031a82153402140431082a74296a276507674a5946576a44072754276a594a574a5a295a87592654265706576a4a564))).map Grid.toRows)
private def box17149_10_gram11_run0 : Option (Grid 12) := box17149_10_gram11_run0Rows.map Grid.ofRows
private theorem box17149_10_gram11_run0_eq : (box17149_10_gram9_right.bind (run row17149Orientation.signs 32 0xa310a387a0647354a154a054a07240726052754251424031a82153402140431082a74296a276507674a5946576a44072754276a594a574a5a295a87592654265706576a4a564)) = box17149_10_gram11_run0 := by decide +kernel

private def box17149_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram11_run0.bind (run row17149Orientation.signs 3 0xa310a387a064))).map Grid.toRows)
private def box17149_10_gram11_run32 : Option (Grid 12) := box17149_10_gram11_run32Rows.map Grid.ofRows
private theorem box17149_10_gram11_run32_eq : (box17149_10_gram11_run0.bind (run row17149Orientation.signs 3 0xa310a387a064)) = box17149_10_gram11_run32 := by decide +kernel

private theorem box17149_10_gram11_run : box17149_10_gram9_right.bind (run row17149Orientation.signs 35 0xa310a387a0647354a154a054a07240726052754251424031a82153402140431082a74296a276507674a5946576a44072754276a594a574a5a295a87592654265706576a4a564) = box17149_10_gram11_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0xa310a387a0647354a154a054a07240726052754251424031a82153402140431082a74296a276507674a5946576a44072754276a594a574a5a295a87592654265706576a4a564 box17149_10_gram11_run0_eq (box17149_10_gram11_run32_eq)

def box17149_10_gram11 : Tree 12 := .close 35 0xa310a387a0647354a154a054a07240726052754251424031a82153402140431082a74296a276507674a5946576a44072754276a594a574a5a295a87592654265706576a4a564
private theorem box17149_10_gram11_checked : box17149_10_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram11_run (by decide +kernel)

def box17149_10_gram9 : Tree 12 := .split 6 0x74a640314310706576a49452 5 6 (132709613642339) box17149_10_gram10 box17149_10_gram11
private theorem box17149_10_gram9_checked : box17149_10_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram9_run box17149_10_gram9_left_eq box17149_10_gram9_right_eq box17149_10_gram10_checked box17149_10_gram11_checked

def box17149_10_gram7 : Tree 12 := .split 15 0x407274a6706576a474a676a474a676a4a56274a6a2965096926550627652 4 5 (35871091317407) box17149_10_gram8 box17149_10_gram9
private theorem box17149_10_gram7_checked : box17149_10_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram7_run box17149_10_gram7_left_eq box17149_10_gram7_right_eq box17149_10_gram8_checked box17149_10_gram9_checked

private def box17149_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram6_right.bind (run row17149Orientation.signs 32 0x70544072504240314310705440724031431074a570544072a56240314310a2547054407240314310507674a54072a562a2547054a5624021214074a571b476a4b754a2544072a56274a5a2547054a56274a5a254a562a29650969265a564))).map Grid.toRows)
private def box17149_10_gram12_run0 : Option (Grid 12) := box17149_10_gram12_run0Rows.map Grid.ofRows
private theorem box17149_10_gram12_run0_eq : (box17149_10_gram6_right.bind (run row17149Orientation.signs 32 0x70544072504240314310705440724031431074a570544072a56240314310a2547054407240314310507674a54072a562a2547054a5624021214074a571b476a4b754a2544072a56274a5a2547054a56274a5a254a562a29650969265a564)) = box17149_10_gram12_run0 := by decide +kernel

private def box17149_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram12_run0.bind (run row17149Orientation.signs 15 0x70544072504240314310705440724031431074a570544072a56240314310))).map Grid.toRows)
private def box17149_10_gram12_run32 : Option (Grid 12) := box17149_10_gram12_run32Rows.map Grid.ofRows
private theorem box17149_10_gram12_run32_eq : (box17149_10_gram12_run0.bind (run row17149Orientation.signs 15 0x70544072504240314310705440724031431074a570544072a56240314310)) = box17149_10_gram12_run32 := by decide +kernel

private theorem box17149_10_gram12_run : box17149_10_gram6_right.bind (run row17149Orientation.signs 47 0x70544072504240314310705440724031431074a570544072a56240314310a2547054407240314310507674a54072a562a2547054a5624021214074a571b476a4b754a2544072a56274a5a2547054a56274a5a254a562a29650969265a564) = box17149_10_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 15 0x70544072504240314310705440724031431074a570544072a56240314310a2547054407240314310507674a54072a562a2547054a5624021214074a571b476a4b754a2544072a56274a5a2547054a56274a5a254a562a29650969265a564 box17149_10_gram12_run0_eq (box17149_10_gram12_run32_eq)

private def box17149_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram12_run32 0 0 4 5 (35871091317407) false).map Grid.toRows)
private def box17149_10_gram12_left : Option (Grid 12) := box17149_10_gram12_leftRows.map Grid.ofRows
private theorem box17149_10_gram12_left_eq : splitChild? row17149Orientation.signs box17149_10_gram12_run32 0 0 4 5 (35871091317407) false = box17149_10_gram12_left := by decide +kernel

private def box17149_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram12_run32 0 0 4 5 (35871091317407) true).map Grid.toRows)
private def box17149_10_gram12_right : Option (Grid 12) := box17149_10_gram12_rightRows.map Grid.ofRows
private theorem box17149_10_gram12_right_eq : splitChild? row17149Orientation.signs box17149_10_gram12_run32 0 0 4 5 (35871091317407) true = box17149_10_gram12_right := by decide +kernel

private def box17149_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram12_left.bind (run row17149Orientation.signs 32 0x428742a6a27676a4843282712140743071307310431074a5327471544072a562754273425142704240312140431051a974a5a254705491434072a56275425142504240314310321074a5a564a254))).map Grid.toRows)
private def box17149_10_gram13_run0 : Option (Grid 12) := box17149_10_gram13_run0Rows.map Grid.ofRows
private theorem box17149_10_gram13_run0_eq : (box17149_10_gram12_left.bind (run row17149Orientation.signs 32 0x428742a6a27676a4843282712140743071307310431074a5327471544072a562754273425142704240312140431051a974a5a254705491434072a56275425142504240314310321074a5a564a254)) = box17149_10_gram13_run0 := by decide +kernel

private def box17149_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram13_run0.bind (run row17149Orientation.signs 7 0x428742a6a27676a4843282712140))).map Grid.toRows)
private def box17149_10_gram13_run32 : Option (Grid 12) := box17149_10_gram13_run32Rows.map Grid.ofRows
private theorem box17149_10_gram13_run32_eq : (box17149_10_gram13_run0.bind (run row17149Orientation.signs 7 0x428742a6a27676a4843282712140)) = box17149_10_gram13_run32 := by decide +kernel

private theorem box17149_10_gram13_run : box17149_10_gram12_left.bind (run row17149Orientation.signs 39 0x428742a6a27676a4843282712140743071307310431074a5327471544072a562754273425142704240312140431051a974a5a254705491434072a56275425142504240314310321074a5a564a254) = box17149_10_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 7 0x428742a6a27676a4843282712140743071307310431074a5327471544072a562754273425142704240312140431051a974a5a254705491434072a56275425142504240314310321074a5a564a254 box17149_10_gram13_run0_eq (box17149_10_gram13_run32_eq)

def box17149_10_gram13 : Tree 12 := .close 39 0x428742a6a27676a4843282712140743071307310431074a5327471544072a562754273425142704240312140431051a974a5a254705491434072a56275425142504240314310321074a5a564a254
private theorem box17149_10_gram13_checked : box17149_10_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram13_run (by decide +kernel)

private def box17149_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram12_right.bind (run row17149Orientation.signs 32 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a0548562864275427342514270425042843282714031634021407130431051a974a53274a0724072a56270424031431074a5a2547154705491434072a562754273425142504240314310321074a5a564a2544072403121404310))).map Grid.toRows)
private def box17149_10_gram14_run0 : Option (Grid 12) := box17149_10_gram14_run0Rows.map Grid.ofRows
private theorem box17149_10_gram14_run0_eq : (box17149_10_gram12_right.bind (run row17149Orientation.signs 32 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a0548562864275427342514270425042843282714031634021407130431051a974a53274a0724072a56270424031431074a5a2547154705491434072a562754273425142504240314310321074a5a564a2544072403121404310)) = box17149_10_gram14_run0 := by decide +kernel

private def box17149_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram14_run0.bind (run row17149Orientation.signs 27 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a054856286427542734251427042504284328271403163402140))).map Grid.toRows)
private def box17149_10_gram14_run32 : Option (Grid 12) := box17149_10_gram14_run32Rows.map Grid.ofRows
private theorem box17149_10_gram14_run32_eq : (box17149_10_gram14_run0.bind (run row17149Orientation.signs 27 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a054856286427542734251427042504284328271403163402140)) = box17149_10_gram14_run32 := by decide +kernel

private theorem box17149_10_gram14_run : box17149_10_gram12_right.bind (run row17149Orientation.signs 59 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a0548562864275427342514270425042843282714031634021407130431051a974a53274a0724072a56270424031431074a5a2547154705491434072a562754273425142504240314310321074a5a564a2544072403121404310) = box17149_10_gram14_run32 :=
  run_from_eq row17149Orientation.signs 32 27 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a0548562864275427342514270425042843282714031634021407130431051a974a53274a0724072a56270424031431074a5a2547154705491434072a562754273425142504240314310321074a5a564a2544072403121404310 box17149_10_gram14_run0_eq (box17149_10_gram14_run32_eq)

def box17149_10_gram14 : Tree 12 := .close 59 0x87a1a871a851a1307130731051a9a38791a571a5a175a8745174a364a0548562864275427342514270425042843282714031634021407130431051a974a53274a0724072a56270424031431074a5a2547154705491434072a562754273425142504240314310321074a5a564a2544072403121404310
private theorem box17149_10_gram14_checked : box17149_10_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram14_run (by decide +kernel)

def box17149_10_gram12 : Tree 12 := .split 47 0x70544072504240314310705440724031431074a570544072a56240314310a2547054407240314310507674a54072a562a2547054a5624021214074a571b476a4b754a2544072a56274a5a2547054a56274a5a254a562a29650969265a564 4 5 (35871091317407) box17149_10_gram13 box17149_10_gram14
private theorem box17149_10_gram12_checked : box17149_10_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram12_run box17149_10_gram12_left_eq box17149_10_gram12_right_eq box17149_10_gram13_checked box17149_10_gram14_checked

def box17149_10_gram6 : Tree 12 := .split 0 0x0 5 6 (143111761267687) box17149_10_gram7 box17149_10_gram12
private theorem box17149_10_gram6_checked : box17149_10_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram6_run box17149_10_gram6_left_eq box17149_10_gram6_right_eq box17149_10_gram7_checked box17149_10_gram12_checked

private theorem box17149_10_gram15_run : box17149_10_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram5_right

private def box17149_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram5_right 0 0 5 6 (143111761267687) false).map Grid.toRows)
private def box17149_10_gram15_left : Option (Grid 12) := box17149_10_gram15_leftRows.map Grid.ofRows
private theorem box17149_10_gram15_left_eq : splitChild? row17149Orientation.signs box17149_10_gram5_right 0 0 5 6 (143111761267687) false = box17149_10_gram15_left := by decide +kernel

private def box17149_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram5_right 0 0 5 6 (143111761267687) true).map Grid.toRows)
private def box17149_10_gram15_right : Option (Grid 12) := box17149_10_gram15_rightRows.map Grid.ofRows
private theorem box17149_10_gram15_right_eq : splitChild? row17149Orientation.signs box17149_10_gram5_right 0 0 5 6 (143111761267687) true = box17149_10_gram15_right := by decide +kernel

private def box17149_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram15_left.bind (run row17149Orientation.signs 5 0xa2965096926550627652))).map Grid.toRows)
private def box17149_10_gram16_run0 : Option (Grid 12) := box17149_10_gram16_run0Rows.map Grid.ofRows
private theorem box17149_10_gram16_run0_eq : (box17149_10_gram15_left.bind (run row17149Orientation.signs 5 0xa2965096926550627652)) = box17149_10_gram16_run0 := by decide +kernel

private theorem box17149_10_gram16_run : box17149_10_gram15_left.bind (run row17149Orientation.signs 5 0xa2965096926550627652) = box17149_10_gram16_run0 :=
  box17149_10_gram16_run0_eq

private def box17149_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram16_run0 0 0 4 5 (58801836223723) false).map Grid.toRows)
private def box17149_10_gram16_left : Option (Grid 12) := box17149_10_gram16_leftRows.map Grid.ofRows
private theorem box17149_10_gram16_left_eq : splitChild? row17149Orientation.signs box17149_10_gram16_run0 0 0 4 5 (58801836223723) false = box17149_10_gram16_left := by decide +kernel

private def box17149_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram16_run0 0 0 4 5 (58801836223723) true).map Grid.toRows)
private def box17149_10_gram16_right : Option (Grid 12) := box17149_10_gram16_rightRows.map Grid.ofRows
private theorem box17149_10_gram16_right_eq : splitChild? row17149Orientation.signs box17149_10_gram16_run0 0 0 4 5 (58801836223723) true = box17149_10_gram16_right := by decide +kernel

private def box17149_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram16_left.bind (run row17149Orientation.signs 30 0x74a6706576a440724031431074a6706576a440724031431074a6706576a440724031431074a6706576a4407274a6706576a474a676a474a676a4a564))).map Grid.toRows)
private def box17149_10_gram17_run0 : Option (Grid 12) := box17149_10_gram17_run0Rows.map Grid.ofRows
private theorem box17149_10_gram17_run0_eq : (box17149_10_gram16_left.bind (run row17149Orientation.signs 30 0x74a6706576a440724031431074a6706576a440724031431074a6706576a440724031431074a6706576a4407274a6706576a474a676a474a676a4a564)) = box17149_10_gram17_run0 := by decide +kernel

private theorem box17149_10_gram17_run : box17149_10_gram16_left.bind (run row17149Orientation.signs 30 0x74a6706576a440724031431074a6706576a440724031431074a6706576a440724031431074a6706576a4407274a6706576a474a676a474a676a4a564) = box17149_10_gram17_run0 :=
  box17149_10_gram17_run0_eq

private def box17149_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram17_run0 0 0 5 6 (132709613642339) false).map Grid.toRows)
private def box17149_10_gram17_left : Option (Grid 12) := box17149_10_gram17_leftRows.map Grid.ofRows
private theorem box17149_10_gram17_left_eq : splitChild? row17149Orientation.signs box17149_10_gram17_run0 0 0 5 6 (132709613642339) false = box17149_10_gram17_left := by decide +kernel

private def box17149_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram17_run0 0 0 5 6 (132709613642339) true).map Grid.toRows)
private def box17149_10_gram17_right : Option (Grid 12) := box17149_10_gram17_rightRows.map Grid.ofRows
private theorem box17149_10_gram17_right_eq : splitChild? row17149Orientation.signs box17149_10_gram17_run0 0 0 5 6 (132709613642339) true = box17149_10_gram17_right := by decide +kernel

private def box17149_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram17_left.bind (run row17149Orientation.signs 32 0x4071403171307310431074a571a5a5b4ba54a154715440727542734251427042403121404310429674a59465a5644072a5629452754240313290431074a6a29592654265706571b476a4b7544072765240314310))).map Grid.toRows)
private def box17149_10_gram18_run0 : Option (Grid 12) := box17149_10_gram18_run0Rows.map Grid.ofRows
private theorem box17149_10_gram18_run0_eq : (box17149_10_gram17_left.bind (run row17149Orientation.signs 32 0x4071403171307310431074a571a5a5b4ba54a154715440727542734251427042403121404310429674a59465a5644072a5629452754240313290431074a6a29592654265706571b476a4b7544072765240314310)) = box17149_10_gram18_run0 := by decide +kernel

private def box17149_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram18_run0.bind (run row17149Orientation.signs 10 0x4071403171307310431074a571a5a5b4ba54a154))).map Grid.toRows)
private def box17149_10_gram18_run32 : Option (Grid 12) := box17149_10_gram18_run32Rows.map Grid.ofRows
private theorem box17149_10_gram18_run32_eq : (box17149_10_gram18_run0.bind (run row17149Orientation.signs 10 0x4071403171307310431074a571a5a5b4ba54a154)) = box17149_10_gram18_run32 := by decide +kernel

private theorem box17149_10_gram18_run : box17149_10_gram17_left.bind (run row17149Orientation.signs 42 0x4071403171307310431074a571a5a5b4ba54a154715440727542734251427042403121404310429674a59465a5644072a5629452754240313290431074a6a29592654265706571b476a4b7544072765240314310) = box17149_10_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 10 0x4071403171307310431074a571a5a5b4ba54a154715440727542734251427042403121404310429674a59465a5644072a5629452754240313290431074a6a29592654265706571b476a4b7544072765240314310 box17149_10_gram18_run0_eq (box17149_10_gram18_run32_eq)

def box17149_10_gram18 : Tree 12 := .close 42 0x4071403171307310431074a571a5a5b4ba54a154715440727542734251427042403121404310429674a59465a5644072a5629452754240313290431074a6a29592654265706571b476a4b7544072765240314310
private theorem box17149_10_gram18_checked : box17149_10_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram18_run (by decide +kernel)

private def box17149_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram17_right.bind (run row17149Orientation.signs 32 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054407273425142403121404310507674a576a470544072a5624031431074a5706571b4b754a25484b250924072a5623290429674a5a295946592657065a564a562))).map Grid.toRows)
private def box17149_10_gram19_run0 : Option (Grid 12) := box17149_10_gram19_run0Rows.map Grid.ofRows
private theorem box17149_10_gram19_run0_eq : (box17149_10_gram17_right.bind (run row17149Orientation.signs 32 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054407273425142403121404310507674a576a470544072a5624031431074a5706571b4b754a25484b250924072a5623290429674a5a295946592657065a564a562)) = box17149_10_gram19_run0 := by decide +kernel

private def box17149_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram19_run0.bind (run row17149Orientation.signs 20 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054))).map Grid.toRows)
private def box17149_10_gram19_run32 : Option (Grid 12) := box17149_10_gram19_run32Rows.map Grid.ofRows
private theorem box17149_10_gram19_run32_eq : (box17149_10_gram19_run0.bind (run row17149Orientation.signs 20 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054)) = box17149_10_gram19_run32 := by decide +kernel

private theorem box17149_10_gram19_run : box17149_10_gram17_right.bind (run row17149Orientation.signs 52 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054407273425142403121404310507674a576a470544072a5624031431074a5706571b4b754a25484b250924072a5623290429674a5a295946592657065a564a562) = box17149_10_gram19_run32 :=
  run_from_eq row17149Orientation.signs 32 20 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054407273425142403121404310507674a576a470544072a5624031431074a5706571b4b754a25484b250924072a5623290429674a5a295946592657065a564a562 box17149_10_gram19_run0_eq (box17149_10_gram19_run32_eq)

def box17149_10_gram19 : Tree 12 := .close 52 0xa57475627642a5717130742042875142704284328271403121407130431082a7a874327471547054407273425142403121404310507674a576a470544072a5624031431074a5706571b4b754a25484b250924072a5623290429674a5a295946592657065a564a562
private theorem box17149_10_gram19_checked : box17149_10_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram19_run (by decide +kernel)

def box17149_10_gram17 : Tree 12 := .split 30 0x74a6706576a440724031431074a6706576a440724031431074a6706576a440724031431074a6706576a4407274a6706576a474a676a474a676a4a564 5 6 (132709613642339) box17149_10_gram18 box17149_10_gram19
private theorem box17149_10_gram17_checked : box17149_10_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram17_run box17149_10_gram17_left_eq box17149_10_gram17_right_eq box17149_10_gram18_checked box17149_10_gram19_checked

private def box17149_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram16_right.bind (run row17149Orientation.signs 14 0x74a5403143104072a562706576a471a474a5a294a562a2959465a564))).map Grid.toRows)
private def box17149_10_gram20_run0 : Option (Grid 12) := box17149_10_gram20_run0Rows.map Grid.ofRows
private theorem box17149_10_gram20_run0_eq : (box17149_10_gram16_right.bind (run row17149Orientation.signs 14 0x74a5403143104072a562706576a471a474a5a294a562a2959465a564)) = box17149_10_gram20_run0 := by decide +kernel

private theorem box17149_10_gram20_run : box17149_10_gram16_right.bind (run row17149Orientation.signs 14 0x74a5403143104072a562706576a471a474a5a294a562a2959465a564) = box17149_10_gram20_run0 :=
  box17149_10_gram20_run0_eq

private def box17149_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram20_run0 0 0 5 6 (132709613642339) false).map Grid.toRows)
private def box17149_10_gram20_left : Option (Grid 12) := box17149_10_gram20_leftRows.map Grid.ofRows
private theorem box17149_10_gram20_left_eq : splitChild? row17149Orientation.signs box17149_10_gram20_run0 0 0 5 6 (132709613642339) false = box17149_10_gram20_left := by decide +kernel

private def box17149_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram20_run0 0 0 5 6 (132709613642339) true).map Grid.toRows)
private def box17149_10_gram20_right : Option (Grid 12) := box17149_10_gram20_rightRows.map Grid.ofRows
private theorem box17149_10_gram20_right_eq : splitChild? row17149Orientation.signs box17149_10_gram20_run0 0 0 5 6 (132709613642339) true = box17149_10_gram20_right := by decide +kernel

private def box17149_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram20_left.bind (run row17149Orientation.signs 32 0x40724031431074a5a562756240314310706576a4a2544072a5624031431074a5a2544072a5624031431074a57065a2943290946042965096946592654072a5627652))).map Grid.toRows)
private def box17149_10_gram21_run0 : Option (Grid 12) := box17149_10_gram21_run0Rows.map Grid.ofRows
private theorem box17149_10_gram21_run0_eq : (box17149_10_gram20_left.bind (run row17149Orientation.signs 32 0x40724031431074a5a562756240314310706576a4a2544072a5624031431074a5a2544072a5624031431074a57065a2943290946042965096946592654072a5627652)) = box17149_10_gram21_run0 := by decide +kernel

private def box17149_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram21_run0.bind (run row17149Orientation.signs 1 0x4072))).map Grid.toRows)
private def box17149_10_gram21_run32 : Option (Grid 12) := box17149_10_gram21_run32Rows.map Grid.ofRows
private theorem box17149_10_gram21_run32_eq : (box17149_10_gram21_run0.bind (run row17149Orientation.signs 1 0x4072)) = box17149_10_gram21_run32 := by decide +kernel

private theorem box17149_10_gram21_run : box17149_10_gram20_left.bind (run row17149Orientation.signs 33 0x40724031431074a5a562756240314310706576a4a2544072a5624031431074a5a2544072a5624031431074a57065a2943290946042965096946592654072a5627652) = box17149_10_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0x40724031431074a5a562756240314310706576a4a2544072a5624031431074a5a2544072a5624031431074a57065a2943290946042965096946592654072a5627652 box17149_10_gram21_run0_eq (box17149_10_gram21_run32_eq)

private def box17149_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram21_run32 0 0 4 5 (64534522450302) false).map Grid.toRows)
private def box17149_10_gram21_left : Option (Grid 12) := box17149_10_gram21_leftRows.map Grid.ofRows
private theorem box17149_10_gram21_left_eq : splitChild? row17149Orientation.signs box17149_10_gram21_run32 0 0 4 5 (64534522450302) false = box17149_10_gram21_left := by decide +kernel

private def box17149_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram21_run32 0 0 4 5 (64534522450302) true).map Grid.toRows)
private def box17149_10_gram21_right : Option (Grid 12) := box17149_10_gram21_rightRows.map Grid.ofRows
private theorem box17149_10_gram21_right_eq : splitChild? row17149Orientation.signs box17149_10_gram21_run32 0 0 4 5 (64534522450302) true = box17149_10_gram21_right := by decide +kernel

private def box17149_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram21_left.bind (run row17149Orientation.signs 23 0x7420428774a5a5b4ba62754284328271713082a774a5a295a87542653274a564b254a25471547342514270422140))).map Grid.toRows)
private def box17149_10_gram22_run0 : Option (Grid 12) := box17149_10_gram22_run0Rows.map Grid.ofRows
private theorem box17149_10_gram22_run0_eq : (box17149_10_gram21_left.bind (run row17149Orientation.signs 23 0x7420428774a5a5b4ba62754284328271713082a774a5a295a87542653274a564b254a25471547342514270422140)) = box17149_10_gram22_run0 := by decide +kernel

private theorem box17149_10_gram22_run : box17149_10_gram21_left.bind (run row17149Orientation.signs 23 0x7420428774a5a5b4ba62754284328271713082a774a5a295a87542653274a564b254a25471547342514270422140) = box17149_10_gram22_run0 :=
  box17149_10_gram22_run0_eq

def box17149_10_gram22 : Tree 12 := .close 23 0x7420428774a5a5b4ba62754284328271713082a774a5a295a87542653274a564b254a25471547342514270422140
private theorem box17149_10_gram22_checked : box17149_10_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram22_run (by decide +kernel)

private def box17149_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram21_right.bind (run row17149Orientation.signs 32 0x428774a575628432a57182715140713043105096507676a4327471544072a56260527342514270424031214043104296507674a5a295946576a4a56440314310))).map Grid.toRows)
private def box17149_10_gram23_run0 : Option (Grid 12) := box17149_10_gram23_run0Rows.map Grid.ofRows
private theorem box17149_10_gram23_run0_eq : (box17149_10_gram21_right.bind (run row17149Orientation.signs 32 0x428774a575628432a57182715140713043105096507676a4327471544072a56260527342514270424031214043104296507674a5a295946576a4a56440314310)) = box17149_10_gram23_run0 := by decide +kernel

private theorem box17149_10_gram23_run : box17149_10_gram21_right.bind (run row17149Orientation.signs 32 0x428774a575628432a57182715140713043105096507676a4327471544072a56260527342514270424031214043104296507674a5a295946576a4a56440314310) = box17149_10_gram23_run0 :=
  box17149_10_gram23_run0_eq

def box17149_10_gram23 : Tree 12 := .close 32 0x428774a575628432a57182715140713043105096507676a4327471544072a56260527342514270424031214043104296507674a5a295946576a4a56440314310
private theorem box17149_10_gram23_checked : box17149_10_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram23_run (by decide +kernel)

def box17149_10_gram21 : Tree 12 := .split 33 0x40724031431074a5a562756240314310706576a4a2544072a5624031431074a5a2544072a5624031431074a57065a2943290946042965096946592654072a5627652 4 5 (64534522450302) box17149_10_gram22 box17149_10_gram23
private theorem box17149_10_gram21_checked : box17149_10_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram21_run box17149_10_gram21_left_eq box17149_10_gram21_right_eq box17149_10_gram22_checked box17149_10_gram23_checked

private def box17149_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram20_right.bind (run row17149Orientation.signs 32 0x4287843282712140713073104310327471547054407273425142403121407120431082a7507674a576a44072a5624031329021404310429674a5a29594659265a56470544072a56240314310))).map Grid.toRows)
private def box17149_10_gram24_run0 : Option (Grid 12) := box17149_10_gram24_run0Rows.map Grid.ofRows
private theorem box17149_10_gram24_run0_eq : (box17149_10_gram20_right.bind (run row17149Orientation.signs 32 0x4287843282712140713073104310327471547054407273425142403121407120431082a7507674a576a44072a5624031329021404310429674a5a29594659265a56470544072a56240314310)) = box17149_10_gram24_run0 := by decide +kernel

private def box17149_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram24_run0.bind (run row17149Orientation.signs 6 0x428784328271214071307310))).map Grid.toRows)
private def box17149_10_gram24_run32 : Option (Grid 12) := box17149_10_gram24_run32Rows.map Grid.ofRows
private theorem box17149_10_gram24_run32_eq : (box17149_10_gram24_run0.bind (run row17149Orientation.signs 6 0x428784328271214071307310)) = box17149_10_gram24_run32 := by decide +kernel

private theorem box17149_10_gram24_run : box17149_10_gram20_right.bind (run row17149Orientation.signs 38 0x4287843282712140713073104310327471547054407273425142403121407120431082a7507674a576a44072a5624031329021404310429674a5a29594659265a56470544072a56240314310) = box17149_10_gram24_run32 :=
  run_from_eq row17149Orientation.signs 32 6 0x4287843282712140713073104310327471547054407273425142403121407120431082a7507674a576a44072a5624031329021404310429674a5a29594659265a56470544072a56240314310 box17149_10_gram24_run0_eq (box17149_10_gram24_run32_eq)

def box17149_10_gram24 : Tree 12 := .close 38 0x4287843282712140713073104310327471547054407273425142403121407120431082a7507674a576a44072a5624031329021404310429674a5a29594659265a56470544072a56240314310
private theorem box17149_10_gram24_checked : box17149_10_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram24_run (by decide +kernel)

def box17149_10_gram20 : Tree 12 := .split 14 0x74a5403143104072a562706576a471a474a5a294a562a2959465a564 5 6 (132709613642339) box17149_10_gram21 box17149_10_gram24
private theorem box17149_10_gram20_checked : box17149_10_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram20_run box17149_10_gram20_left_eq box17149_10_gram20_right_eq box17149_10_gram21_checked box17149_10_gram24_checked

def box17149_10_gram16 : Tree 12 := .split 5 0xa2965096926550627652 4 5 (58801836223723) box17149_10_gram17 box17149_10_gram20
private theorem box17149_10_gram16_checked : box17149_10_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram16_run box17149_10_gram16_left_eq box17149_10_gram16_right_eq box17149_10_gram17_checked box17149_10_gram20_checked

private def box17149_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram15_right.bind (run row17149Orientation.signs 32 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a2544072734240314310321074a570544072a56240312140431074a5a25470544072a562507674a576a471a4a2547054a5624021214074a5a254a562a2944296509694659265a564))).map Grid.toRows)
private def box17149_10_gram25_run0 : Option (Grid 12) := box17149_10_gram25_run0Rows.map Grid.ofRows
private theorem box17149_10_gram25_run0_eq : (box17149_10_gram15_right.bind (run row17149Orientation.signs 32 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a2544072734240314310321074a570544072a56240312140431074a5a25470544072a562507674a576a471a4a2547054a5624021214074a5a254a562a2944296509694659265a564)) = box17149_10_gram25_run0 := by decide +kernel

private def box17149_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram25_run0.bind (run row17149Orientation.signs 29 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a254407273424031))).map Grid.toRows)
private def box17149_10_gram25_run32 : Option (Grid 12) := box17149_10_gram25_run32Rows.map Grid.ofRows
private theorem box17149_10_gram25_run32_eq : (box17149_10_gram25_run0.bind (run row17149Orientation.signs 29 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a254407273424031)) = box17149_10_gram25_run32 := by decide +kernel

private theorem box17149_10_gram25_run : box17149_10_gram15_right.bind (run row17149Orientation.signs 61 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a2544072734240314310321074a570544072a56240312140431074a5a25470544072a562507674a576a471a4a2547054a5624021214074a5a254a562a2944296509694659265a564) = box17149_10_gram25_run32 :=
  run_from_eq row17149Orientation.signs 32 29 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a2544072734240314310321074a570544072a56240312140431074a5a25470544072a562507674a576a471a4a2547054a5624021214074a5a254a562a2944296509694659265a564 box17149_10_gram25_run0_eq (box17149_10_gram25_run32_eq)

def box17149_10_gram25 : Tree 12 := .close 61 0xa76476427420428776a48432827140313240214082307130431074a571a5327480737043a562734251424031214043103274a2544072734240314310321074a570544072a56240312140431074a5a25470544072a562507674a576a471a4a2547054a5624021214074a5a254a562a2944296509694659265a564
private theorem box17149_10_gram25_checked : box17149_10_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram25_run (by decide +kernel)

def box17149_10_gram15 : Tree 12 := .split 0 0x0 5 6 (143111761267687) box17149_10_gram16 box17149_10_gram25
private theorem box17149_10_gram15_checked : box17149_10_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram15_run box17149_10_gram15_left_eq box17149_10_gram15_right_eq box17149_10_gram16_checked box17149_10_gram25_checked

def box17149_10_gram5 : Tree 12 := .split 0 0x0 4 5 (47336463770565) box17149_10_gram6 box17149_10_gram15
private theorem box17149_10_gram5_checked : box17149_10_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram5_run box17149_10_gram5_left_eq box17149_10_gram5_right_eq box17149_10_gram6_checked box17149_10_gram15_checked

private theorem box17149_10_gram26_run : box17149_10_gram4_right.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram4_right :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram4_right

private def box17149_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram4_right 0 0 4 5 (46752728519580) false).map Grid.toRows)
private def box17149_10_gram26_left : Option (Grid 12) := box17149_10_gram26_leftRows.map Grid.ofRows
private theorem box17149_10_gram26_left_eq : splitChild? row17149Orientation.signs box17149_10_gram4_right 0 0 4 5 (46752728519580) false = box17149_10_gram26_left := by decide +kernel

private def box17149_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram4_right 0 0 4 5 (46752728519580) true).map Grid.toRows)
private def box17149_10_gram26_right : Option (Grid 12) := box17149_10_gram26_rightRows.map Grid.ofRows
private theorem box17149_10_gram26_right_eq : splitChild? row17149Orientation.signs box17149_10_gram4_right 0 0 4 5 (46752728519580) true = box17149_10_gram26_right := by decide +kernel

private def box17149_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram26_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_10_gram27_run0 : Option (Grid 12) := box17149_10_gram27_run0Rows.map Grid.ofRows
private theorem box17149_10_gram27_run0_eq : (box17149_10_gram26_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_10_gram27_run0 := by decide +kernel

private theorem box17149_10_gram27_run : box17149_10_gram26_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_10_gram27_run0 :=
  box17149_10_gram27_run0_eq

private def box17149_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram27_run0 0 0 5 6 (184720351769079) false).map Grid.toRows)
private def box17149_10_gram27_left : Option (Grid 12) := box17149_10_gram27_leftRows.map Grid.ofRows
private theorem box17149_10_gram27_left_eq : splitChild? row17149Orientation.signs box17149_10_gram27_run0 0 0 5 6 (184720351769079) false = box17149_10_gram27_left := by decide +kernel

private def box17149_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram27_run0 0 0 5 6 (184720351769079) true).map Grid.toRows)
private def box17149_10_gram27_right : Option (Grid 12) := box17149_10_gram27_rightRows.map Grid.ofRows
private theorem box17149_10_gram27_right_eq : splitChild? row17149Orientation.signs box17149_10_gram27_run0 0 0 5 6 (184720351769079) true = box17149_10_gram27_right := by decide +kernel

private def box17149_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram27_left.bind (run row17149Orientation.signs 4 0x74a5a562a2969265))).map Grid.toRows)
private def box17149_10_gram28_run0 : Option (Grid 12) := box17149_10_gram28_run0Rows.map Grid.ofRows
private theorem box17149_10_gram28_run0_eq : (box17149_10_gram27_left.bind (run row17149Orientation.signs 4 0x74a5a562a2969265)) = box17149_10_gram28_run0 := by decide +kernel

private theorem box17149_10_gram28_run : box17149_10_gram27_left.bind (run row17149Orientation.signs 4 0x74a5a562a2969265) = box17149_10_gram28_run0 :=
  box17149_10_gram28_run0_eq

private def box17149_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram28_run0 0 0 4 5 (35579223691915) false).map Grid.toRows)
private def box17149_10_gram28_left : Option (Grid 12) := box17149_10_gram28_leftRows.map Grid.ofRows
private theorem box17149_10_gram28_left_eq : splitChild? row17149Orientation.signs box17149_10_gram28_run0 0 0 4 5 (35579223691915) false = box17149_10_gram28_left := by decide +kernel

private def box17149_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram28_run0 0 0 4 5 (35579223691915) true).map Grid.toRows)
private def box17149_10_gram28_right : Option (Grid 12) := box17149_10_gram28_rightRows.map Grid.ofRows
private theorem box17149_10_gram28_right_eq : splitChild? row17149Orientation.signs box17149_10_gram28_run0 0 0 4 5 (35579223691915) true = box17149_10_gram28_right := by decide +kernel

private def box17149_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram28_left.bind (run row17149Orientation.signs 32 0x7310735471547542714251427042403121404310428774a570544072a5627542402182a774a5a874a254705484b2a5627542429674a59465a564b254a254754240212140))).map Grid.toRows)
private def box17149_10_gram29_run0 : Option (Grid 12) := box17149_10_gram29_run0Rows.map Grid.ofRows
private theorem box17149_10_gram29_run0_eq : (box17149_10_gram28_left.bind (run row17149Orientation.signs 32 0x7310735471547542714251427042403121404310428774a570544072a5627542402182a774a5a874a254705484b2a5627542429674a59465a564b254a254754240212140)) = box17149_10_gram29_run0 := by decide +kernel

private def box17149_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram29_run0.bind (run row17149Orientation.signs 2 0x73107354))).map Grid.toRows)
private def box17149_10_gram29_run32 : Option (Grid 12) := box17149_10_gram29_run32Rows.map Grid.ofRows
private theorem box17149_10_gram29_run32_eq : (box17149_10_gram29_run0.bind (run row17149Orientation.signs 2 0x73107354)) = box17149_10_gram29_run32 := by decide +kernel

private theorem box17149_10_gram29_run : box17149_10_gram28_left.bind (run row17149Orientation.signs 34 0x7310735471547542714251427042403121404310428774a570544072a5627542402182a774a5a874a254705484b2a5627542429674a59465a564b254a254754240212140) = box17149_10_gram29_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0x7310735471547542714251427042403121404310428774a570544072a5627542402182a774a5a874a254705484b2a5627542429674a59465a564b254a254754240212140 box17149_10_gram29_run0_eq (box17149_10_gram29_run32_eq)

def box17149_10_gram29 : Tree 12 := .close 34 0x7310735471547542714251427042403121404310428774a570544072a5627542402182a774a5a874a254705484b2a5627542429674a59465a564b254a254754240212140
private theorem box17149_10_gram29_checked : box17149_10_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram29_run (by decide +kernel)

private def box17149_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram28_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram30_run0 : Option (Grid 12) := box17149_10_gram30_run0Rows.map Grid.ofRows
private theorem box17149_10_gram30_run0_eq : (box17149_10_gram28_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram30_run0 := by decide +kernel

private theorem box17149_10_gram30_run : box17149_10_gram28_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram30_run0 :=
  box17149_10_gram30_run0_eq

def box17149_10_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram30_checked : box17149_10_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram30_run (by decide +kernel)

def box17149_10_gram28 : Tree 12 := .split 4 0x74a5a562a2969265 4 5 (35579223691915) box17149_10_gram29 box17149_10_gram30
private theorem box17149_10_gram28_checked : box17149_10_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram28_run box17149_10_gram28_left_eq box17149_10_gram28_right_eq box17149_10_gram29_checked box17149_10_gram30_checked

private def box17149_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram27_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram31_run0 : Option (Grid 12) := box17149_10_gram31_run0Rows.map Grid.ofRows
private theorem box17149_10_gram31_run0_eq : (box17149_10_gram27_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram31_run0 := by decide +kernel

private theorem box17149_10_gram31_run : box17149_10_gram27_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram31_run0 :=
  box17149_10_gram31_run0_eq

def box17149_10_gram31 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram31_checked : box17149_10_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram31_run (by decide +kernel)

def box17149_10_gram27 : Tree 12 := .split 1 0xa564 5 6 (184720351769079) box17149_10_gram28 box17149_10_gram31
private theorem box17149_10_gram27_checked : box17149_10_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram27_run box17149_10_gram27_left_eq box17149_10_gram27_right_eq box17149_10_gram28_checked box17149_10_gram31_checked

private def box17149_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram32_run0 : Option (Grid 12) := box17149_10_gram32_run0Rows.map Grid.ofRows
private theorem box17149_10_gram32_run0_eq : (box17149_10_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram32_run0 := by decide +kernel

private theorem box17149_10_gram32_run : box17149_10_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram32_run0 :=
  box17149_10_gram32_run0_eq

def box17149_10_gram32 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram32_checked : box17149_10_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram32_run (by decide +kernel)

def box17149_10_gram26 : Tree 12 := .split 0 0x0 4 5 (46752728519580) box17149_10_gram27 box17149_10_gram32
private theorem box17149_10_gram26_checked : box17149_10_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram26_run box17149_10_gram26_left_eq box17149_10_gram26_right_eq box17149_10_gram27_checked box17149_10_gram32_checked

def box17149_10_gram4 : Tree 12 := .split 0 0x0 5 6 (163916056518383) box17149_10_gram5 box17149_10_gram26
private theorem box17149_10_gram4_checked : box17149_10_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram4_run box17149_10_gram4_left_eq box17149_10_gram4_right_eq box17149_10_gram5_checked box17149_10_gram26_checked

private theorem box17149_10_gram33_run : box17149_10_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_10_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_10_gram3_right

private def box17149_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram3_right 0 0 5 6 (146910672985992) false).map Grid.toRows)
private def box17149_10_gram33_left : Option (Grid 12) := box17149_10_gram33_leftRows.map Grid.ofRows
private theorem box17149_10_gram33_left_eq : splitChild? row17149Orientation.signs box17149_10_gram3_right 0 0 5 6 (146910672985992) false = box17149_10_gram33_left := by decide +kernel

private def box17149_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram3_right 0 0 5 6 (146910672985992) true).map Grid.toRows)
private def box17149_10_gram33_right : Option (Grid 12) := box17149_10_gram33_rightRows.map Grid.ofRows
private theorem box17149_10_gram33_right_eq : splitChild? row17149Orientation.signs box17149_10_gram3_right 0 0 5 6 (146910672985992) true = box17149_10_gram33_right := by decide +kernel

private def box17149_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram33_left.bind (run row17149Orientation.signs 2 0x50969265))).map Grid.toRows)
private def box17149_10_gram34_run0 : Option (Grid 12) := box17149_10_gram34_run0Rows.map Grid.ofRows
private theorem box17149_10_gram34_run0_eq : (box17149_10_gram33_left.bind (run row17149Orientation.signs 2 0x50969265)) = box17149_10_gram34_run0 := by decide +kernel

private theorem box17149_10_gram34_run : box17149_10_gram33_left.bind (run row17149Orientation.signs 2 0x50969265) = box17149_10_gram34_run0 :=
  box17149_10_gram34_run0_eq

private def box17149_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram34_run0 0 0 4 5 (93197953583196) false).map Grid.toRows)
private def box17149_10_gram34_left : Option (Grid 12) := box17149_10_gram34_leftRows.map Grid.ofRows
private theorem box17149_10_gram34_left_eq : splitChild? row17149Orientation.signs box17149_10_gram34_run0 0 0 4 5 (93197953583196) false = box17149_10_gram34_left := by decide +kernel

private def box17149_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram34_run0 0 0 4 5 (93197953583196) true).map Grid.toRows)
private def box17149_10_gram34_right : Option (Grid 12) := box17149_10_gram34_rightRows.map Grid.ofRows
private theorem box17149_10_gram34_right_eq : splitChild? row17149Orientation.signs box17149_10_gram34_run0 0 0 4 5 (93197953583196) true = box17149_10_gram34_right := by decide +kernel

private def box17149_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram34_left.bind (run row17149Orientation.signs 10 0x706576a471a474a5a5624021a29421409465a564))).map Grid.toRows)
private def box17149_10_gram35_run0 : Option (Grid 12) := box17149_10_gram35_run0Rows.map Grid.ofRows
private theorem box17149_10_gram35_run0_eq : (box17149_10_gram34_left.bind (run row17149Orientation.signs 10 0x706576a471a474a5a5624021a29421409465a564)) = box17149_10_gram35_run0 := by decide +kernel

private theorem box17149_10_gram35_run : box17149_10_gram34_left.bind (run row17149Orientation.signs 10 0x706576a471a474a5a5624021a29421409465a564) = box17149_10_gram35_run0 :=
  box17149_10_gram35_run0_eq

private def box17149_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram35_run0 0 0 5 6 (134609069501491) false).map Grid.toRows)
private def box17149_10_gram35_left : Option (Grid 12) := box17149_10_gram35_leftRows.map Grid.ofRows
private theorem box17149_10_gram35_left_eq : splitChild? row17149Orientation.signs box17149_10_gram35_run0 0 0 5 6 (134609069501491) false = box17149_10_gram35_left := by decide +kernel

private def box17149_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_10_gram35_run0 0 0 5 6 (134609069501491) true).map Grid.toRows)
private def box17149_10_gram35_right : Option (Grid 12) := box17149_10_gram35_rightRows.map Grid.ofRows
private theorem box17149_10_gram35_right_eq : splitChild? row17149Orientation.signs box17149_10_gram35_run0 0 0 5 6 (134609069501491) true = box17149_10_gram35_right := by decide +kernel

private def box17149_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram35_left.bind (run row17149Orientation.signs 32 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a04310429674a576a4a094a0724072a562756240319460431082a774a576a4a2944072a56240313290946043104296509674a5a2959465926570654072a5627652))).map Grid.toRows)
private def box17149_10_gram36_run0 : Option (Grid 12) := box17149_10_gram36_run0Rows.map Grid.ofRows
private theorem box17149_10_gram36_run0_eq : (box17149_10_gram35_left.bind (run row17149Orientation.signs 32 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a04310429674a576a4a094a0724072a562756240319460431082a774a576a4a2944072a56240313290946043104296509674a5a2959465926570654072a5627652)) = box17149_10_gram36_run0 := by decide +kernel

private def box17149_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram36_run0.bind (run row17149Orientation.signs 32 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a0))).map Grid.toRows)
private def box17149_10_gram36_run32 : Option (Grid 12) := box17149_10_gram36_run32Rows.map Grid.ofRows
private theorem box17149_10_gram36_run32_eq : (box17149_10_gram36_run0.bind (run row17149Orientation.signs 32 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a0)) = box17149_10_gram36_run32 := by decide +kernel

private def box17149_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram36_run32.bind (run row17149Orientation.signs 10 0x428774a676a47642843282717130742043104287))).map Grid.toRows)
private def box17149_10_gram36_run64 : Option (Grid 12) := box17149_10_gram36_run64Rows.map Grid.ofRows
private theorem box17149_10_gram36_run64_eq : (box17149_10_gram36_run32.bind (run row17149Orientation.signs 10 0x428774a676a47642843282717130742043104287)) = box17149_10_gram36_run64 := by decide +kernel

private theorem box17149_10_gram36_run : box17149_10_gram35_left.bind (run row17149Orientation.signs 74 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a04310429674a576a4a094a0724072a562756240319460431082a774a576a4a2944072a56240313290946043104296509674a5a2959465926570654072a5627652) = box17149_10_gram36_run64 :=
  run_from_eq row17149Orientation.signs 32 42 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a04310429674a576a4a094a0724072a562756240319460431082a774a576a4a2944072a56240313290946043104296509674a5a2959465926570654072a5627652 box17149_10_gram36_run0_eq (run_from_eq row17149Orientation.signs 32 10 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a0 box17149_10_gram36_run32_eq (box17149_10_gram36_run64_eq))

def box17149_10_gram36 : Tree 12 := .close 74 0x428774a676a47642843282717130742043104287407270428432827140312140713043104287704284328271403121407130431074a571a532747342514270424031431051a9706576a4407275625042403191a04310429674a576a4a094a0724072a562756240319460431082a774a576a4a2944072a56240313290946043104296509674a5a2959465926570654072a5627652
private theorem box17149_10_gram36_checked : box17149_10_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box17149_10_gram36_run (by decide +kernel)

private def box17149_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram35_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram37_run0 : Option (Grid 12) := box17149_10_gram37_run0Rows.map Grid.ofRows
private theorem box17149_10_gram37_run0_eq : (box17149_10_gram35_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram37_run0 := by decide +kernel

private theorem box17149_10_gram37_run : box17149_10_gram35_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram37_run0 :=
  box17149_10_gram37_run0_eq

def box17149_10_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram37_checked : box17149_10_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram37_run (by decide +kernel)

def box17149_10_gram35 : Tree 12 := .split 10 0x706576a471a474a5a5624021a29421409465a564 5 6 (134609069501491) box17149_10_gram36 box17149_10_gram37
private theorem box17149_10_gram35_checked : box17149_10_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram35_run box17149_10_gram35_left_eq box17149_10_gram35_right_eq box17149_10_gram36_checked box17149_10_gram37_checked

private def box17149_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram34_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram38_run0 : Option (Grid 12) := box17149_10_gram38_run0Rows.map Grid.ofRows
private theorem box17149_10_gram38_run0_eq : (box17149_10_gram34_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram38_run0 := by decide +kernel

private theorem box17149_10_gram38_run : box17149_10_gram34_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram38_run0 :=
  box17149_10_gram38_run0_eq

def box17149_10_gram38 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram38_checked : box17149_10_gram38.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram38_run (by decide +kernel)

def box17149_10_gram34 : Tree 12 := .split 2 0x50969265 4 5 (93197953583196) box17149_10_gram35 box17149_10_gram38
private theorem box17149_10_gram34_checked : box17149_10_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box17149_10_gram34_run box17149_10_gram34_left_eq box17149_10_gram34_right_eq box17149_10_gram35_checked box17149_10_gram38_checked

private def box17149_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_10_gram33_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_10_gram39_run0 : Option (Grid 12) := box17149_10_gram39_run0Rows.map Grid.ofRows
private theorem box17149_10_gram39_run0_eq : (box17149_10_gram33_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_10_gram39_run0 := by decide +kernel

private theorem box17149_10_gram39_run : box17149_10_gram33_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_10_gram39_run0 :=
  box17149_10_gram39_run0_eq

def box17149_10_gram39 : Tree 12 := .close 1 0x6054
private theorem box17149_10_gram39_checked : box17149_10_gram39.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box17149_10_gram39_run (by decide +kernel)

def box17149_10_gram33 : Tree 12 := .split 0 0x0 5 6 (146910672985992) box17149_10_gram34 box17149_10_gram39
private theorem box17149_10_gram33_checked : box17149_10_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram33_run box17149_10_gram33_left_eq box17149_10_gram33_right_eq box17149_10_gram34_checked box17149_10_gram39_checked

def box17149_10_gram3 : Tree 12 := .split 0 0x0 4 5 (70267208676881) box17149_10_gram4 box17149_10_gram33
theorem box17149_10_gram3_checked : box17149_10_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_10_gram3_run box17149_10_gram3_left_eq box17149_10_gram3_right_eq box17149_10_gram4_checked box17149_10_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

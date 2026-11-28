module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram156_left.bind (run row36647Orientation.signs 3 0x21a6a2656154))).map Grid.toRows)
private def box36647_12_gram157_run0 : Option (Grid 11) := box36647_12_gram157_run0Rows.map Grid.ofRows
private theorem box36647_12_gram157_run0_eq : (box36647_12_gram156_left.bind (run row36647Orientation.signs 3 0x21a6a2656154)) = box36647_12_gram157_run0 := by decide +kernel

private theorem box36647_12_gram157_run : box36647_12_gram156_left.bind (run row36647Orientation.signs 3 0x21a6a2656154) = box36647_12_gram157_run0 :=
  box36647_12_gram157_run0_eq

private def box36647_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram157_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram157_left : Option (Grid 11) := box36647_12_gram157_leftRows.map Grid.ofRows
private theorem box36647_12_gram157_left_eq : splitChild? row36647Orientation.signs box36647_12_gram157_run0 0 0 4 5 (63107408756382) false = box36647_12_gram157_left := by decide +kernel

private def box36647_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram157_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram157_right : Option (Grid 11) := box36647_12_gram157_rightRows.map Grid.ofRows
private theorem box36647_12_gram157_right_eq : splitChild? row36647Orientation.signs box36647_12_gram157_run0 0 0 4 5 (63107408756382) true = box36647_12_gram157_right := by decide +kernel

private def box36647_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram157_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram158_run0 : Option (Grid 11) := box36647_12_gram158_run0Rows.map Grid.ofRows
private theorem box36647_12_gram158_run0_eq : (box36647_12_gram157_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram158_run0 := by decide +kernel

private theorem box36647_12_gram158_run : box36647_12_gram157_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram158_run0 :=
  box36647_12_gram158_run0_eq

private def box36647_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram158_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram158_left : Option (Grid 11) := box36647_12_gram158_leftRows.map Grid.ofRows
private theorem box36647_12_gram158_left_eq : splitChild? row36647Orientation.signs box36647_12_gram158_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram158_left := by decide +kernel

private def box36647_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram158_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram158_right : Option (Grid 11) := box36647_12_gram158_rightRows.map Grid.ofRows
private theorem box36647_12_gram158_right_eq : splitChild? row36647Orientation.signs box36647_12_gram158_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram158_right := by decide +kernel

private def box36647_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram158_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram159_run0 : Option (Grid 11) := box36647_12_gram159_run0Rows.map Grid.ofRows
private theorem box36647_12_gram159_run0_eq : (box36647_12_gram158_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram159_run0 := by decide +kernel

private theorem box36647_12_gram159_run : box36647_12_gram158_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram159_run0 :=
  box36647_12_gram159_run0_eq

private def box36647_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram159_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram159_left : Option (Grid 11) := box36647_12_gram159_leftRows.map Grid.ofRows
private theorem box36647_12_gram159_left_eq : splitChild? row36647Orientation.signs box36647_12_gram159_run0 0 0 5 6 (63107408756382) false = box36647_12_gram159_left := by decide +kernel

private def box36647_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram159_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram159_right : Option (Grid 11) := box36647_12_gram159_rightRows.map Grid.ofRows
private theorem box36647_12_gram159_right_eq : splitChild? row36647Orientation.signs box36647_12_gram159_run0 0 0 5 6 (63107408756382) true = box36647_12_gram159_right := by decide +kernel

private def box36647_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram159_left.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram160_run0 : Option (Grid 11) := box36647_12_gram160_run0Rows.map Grid.ofRows
private theorem box36647_12_gram160_run0_eq : (box36647_12_gram159_left.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495a465a2654265a1652165956461546152)) = box36647_12_gram160_run0 := by decide +kernel

private def box36647_12_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram160_run0.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495))).map Grid.toRows)
private def box36647_12_gram160_run8 : Option (Grid 11) := box36647_12_gram160_run8Rows.map Grid.ofRows
private theorem box36647_12_gram160_run8_eq : (box36647_12_gram160_run0.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495)) = box36647_12_gram160_run8 := by decide +kernel

private def box36647_12_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram160_run8.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a9649254))).map Grid.toRows)
private def box36647_12_gram160_run16 : Option (Grid 11) := box36647_12_gram160_run16Rows.map Grid.ofRows
private theorem box36647_12_gram160_run16_eq : (box36647_12_gram160_run8.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a9649254)) = box36647_12_gram160_run16 := by decide +kernel

private def box36647_12_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram160_run16.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a9))).map Grid.toRows)
private def box36647_12_gram160_run24 : Option (Grid 11) := box36647_12_gram160_run24Rows.map Grid.ofRows
private theorem box36647_12_gram160_run24_eq : (box36647_12_gram160_run16.bind (run row36647Orientation.signs 8 0x9574745171207083874280a974929072725470837492874282a980a9)) = box36647_12_gram160_run24 := by decide +kernel

private def box36647_12_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram160_run24.bind (run row36647Orientation.signs 6 0x9574745171207083874280a9))).map Grid.toRows)
private def box36647_12_gram160_run32 : Option (Grid 11) := box36647_12_gram160_run32Rows.map Grid.ofRows
private theorem box36647_12_gram160_run32_eq : (box36647_12_gram160_run24.bind (run row36647Orientation.signs 6 0x9574745171207083874280a9)) = box36647_12_gram160_run32 := by decide +kernel

private theorem box36647_12_gram160_run : box36647_12_gram159_left.bind (run row36647Orientation.signs 38 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495a465a2654265a1652165956461546152) = box36647_12_gram160_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495a465a2654265a1652165956461546152 box36647_12_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495 box36647_12_gram160_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a9649254 box36647_12_gram160_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x9574745171207083874280a974929072725470837492874282a980a9 box36647_12_gram160_run24_eq (box36647_12_gram160_run32_eq))))

def box36647_12_gram160 : Tree 11 := .close 38 0x9574745171207083874280a974929072725470837492874282a980a998647254749290a1904186a4a964925472549154a06260526051405150217495a465a2654265a1652165956461546152
private theorem box36647_12_gram160_checked : box36647_12_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram159_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram160_run (by decide +kernel)

private def box36647_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram159_right.bind (run row36647Orientation.signs 8 0x85a672547492725474927254749286a49254405150217495a4654265216595646154))).map Grid.toRows)
private def box36647_12_gram161_run0 : Option (Grid 11) := box36647_12_gram161_run0Rows.map Grid.ofRows
private theorem box36647_12_gram161_run0_eq : (box36647_12_gram159_right.bind (run row36647Orientation.signs 8 0x85a672547492725474927254749286a49254405150217495a4654265216595646154)) = box36647_12_gram161_run0 := by decide +kernel

private def box36647_12_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram161_run0.bind (run row36647Orientation.signs 8 0x85a672547492725474927254749286a49254))).map Grid.toRows)
private def box36647_12_gram161_run8 : Option (Grid 11) := box36647_12_gram161_run8Rows.map Grid.ofRows
private theorem box36647_12_gram161_run8_eq : (box36647_12_gram161_run0.bind (run row36647Orientation.signs 8 0x85a672547492725474927254749286a49254)) = box36647_12_gram161_run8 := by decide +kernel

private def box36647_12_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram161_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_12_gram161_run16 : Option (Grid 11) := box36647_12_gram161_run16Rows.map Grid.ofRows
private theorem box36647_12_gram161_run16_eq : (box36647_12_gram161_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_12_gram161_run16 := by decide +kernel

private theorem box36647_12_gram161_run : box36647_12_gram159_right.bind (run row36647Orientation.signs 17 0x85a672547492725474927254749286a49254405150217495a4654265216595646154) = box36647_12_gram161_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a672547492725474927254749286a49254405150217495a4654265216595646154 box36647_12_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a672547492725474927254749286a49254 box36647_12_gram161_run8_eq (box36647_12_gram161_run16_eq))

private def box36647_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram161_run16 0 0 5 6 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram161_left : Option (Grid 11) := box36647_12_gram161_leftRows.map Grid.ofRows
private theorem box36647_12_gram161_left_eq : splitChild? row36647Orientation.signs box36647_12_gram161_run16 0 0 5 6 (69320980166923) false = box36647_12_gram161_left := by decide +kernel

private def box36647_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram161_run16 0 0 5 6 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram161_right : Option (Grid 11) := box36647_12_gram161_rightRows.map Grid.ofRows
private theorem box36647_12_gram161_right_eq : splitChild? row36647Orientation.signs box36647_12_gram161_run16 0 0 5 6 (69320980166923) true = box36647_12_gram161_right := by decide +kernel

private def box36647_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram161_left.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a165216598649564865471546154749261526052))).map Grid.toRows)
private def box36647_12_gram162_run0 : Option (Grid 11) := box36647_12_gram162_run0Rows.map Grid.ofRows
private theorem box36647_12_gram162_run0_eq : (box36647_12_gram161_left.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a165216598649564865471546154749261526052)) = box36647_12_gram162_run0 := by decide +kernel

private def box36647_12_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram162_run0.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a1652165))).map Grid.toRows)
private def box36647_12_gram162_run8 : Option (Grid 11) := box36647_12_gram162_run8Rows.map Grid.ofRows
private theorem box36647_12_gram162_run8_eq : (box36647_12_gram162_run0.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a1652165)) = box36647_12_gram162_run8 := by decide +kernel

private def box36647_12_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram162_run8.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021))).map Grid.toRows)
private def box36647_12_gram162_run16 : Option (Grid 11) := box36647_12_gram162_run16Rows.map Grid.ofRows
private theorem box36647_12_gram162_run16_eq : (box36647_12_gram162_run8.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021)) = box36647_12_gram162_run16 := by decide +kernel

private def box36647_12_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram162_run16.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a964))).map Grid.toRows)
private def box36647_12_gram162_run24 : Option (Grid 11) := box36647_12_gram162_run24Rows.map Grid.ofRows
private theorem box36647_12_gram162_run24_eq : (box36647_12_gram162_run16.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a964)) = box36647_12_gram162_run24 := by decide +kernel

private def box36647_12_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram162_run24.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742))).map Grid.toRows)
private def box36647_12_gram162_run32 : Option (Grid 11) := box36647_12_gram162_run32Rows.map Grid.ofRows
private theorem box36647_12_gram162_run32_eq : (box36647_12_gram162_run24.bind (run row36647Orientation.signs 8 0x70657694507476547083749280726072407260528742)) = box36647_12_gram162_run32 := by decide +kernel

private def box36647_12_gram162_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram162_run32.bind (run row36647Orientation.signs 3 0x706576945074))).map Grid.toRows)
private def box36647_12_gram162_run40 : Option (Grid 11) := box36647_12_gram162_run40Rows.map Grid.ofRows
private theorem box36647_12_gram162_run40_eq : (box36647_12_gram162_run32.bind (run row36647Orientation.signs 3 0x706576945074)) = box36647_12_gram162_run40 := by decide +kernel

private theorem box36647_12_gram162_run : box36647_12_gram161_left.bind (run row36647Orientation.signs 43 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a165216598649564865471546154749261526052) = box36647_12_gram162_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a165216598649564865471546154749261526052 box36647_12_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a1652165 box36647_12_gram162_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021 box36647_12_gram162_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a964 box36647_12_gram162_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x70657694507476547083749280726072407260528742 box36647_12_gram162_run32_eq (box36647_12_gram162_run40_eq)))))

def box36647_12_gram162 : Tree 11 := .close 43 0x70657694507476547083749280726072407260528742745140517021712082a982a686a4a96476549254725470838742506180417021502182a681a6a465a2654265a165216598649564865471546154749261526052
private theorem box36647_12_gram162_checked : box36647_12_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram161_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram162_run (by decide +kernel)

private def box36647_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram161_right.bind (run row36647Orientation.signs 8 0x95747451712070838742804182a681a6a2654265a16561546152))).map Grid.toRows)
private def box36647_12_gram163_run0 : Option (Grid 11) := box36647_12_gram163_run0Rows.map Grid.ofRows
private theorem box36647_12_gram163_run0_eq : (box36647_12_gram161_right.bind (run row36647Orientation.signs 8 0x95747451712070838742804182a681a6a2654265a16561546152)) = box36647_12_gram163_run0 := by decide +kernel

private def box36647_12_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram163_run0.bind (run row36647Orientation.signs 5 0x95747451712070838742))).map Grid.toRows)
private def box36647_12_gram163_run8 : Option (Grid 11) := box36647_12_gram163_run8Rows.map Grid.ofRows
private theorem box36647_12_gram163_run8_eq : (box36647_12_gram163_run0.bind (run row36647Orientation.signs 5 0x95747451712070838742)) = box36647_12_gram163_run8 := by decide +kernel

private theorem box36647_12_gram163_run : box36647_12_gram161_right.bind (run row36647Orientation.signs 13 0x95747451712070838742804182a681a6a2654265a16561546152) = box36647_12_gram163_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x95747451712070838742804182a681a6a2654265a16561546152 box36647_12_gram163_run0_eq (box36647_12_gram163_run8_eq)

def box36647_12_gram163 : Tree 11 := .close 13 0x95747451712070838742804182a681a6a2654265a16561546152
private theorem box36647_12_gram163_checked : box36647_12_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram163_run (by decide +kernel)

def box36647_12_gram161 : Tree 11 := .split 17 0x85a672547492725474927254749286a49254405150217495a4654265216595646154 5 6 (69320980166923) box36647_12_gram162 box36647_12_gram163
private theorem box36647_12_gram161_checked : box36647_12_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram161_run box36647_12_gram161_left_eq box36647_12_gram161_right_eq box36647_12_gram162_checked box36647_12_gram163_checked

def box36647_12_gram159 : Tree 11 := .split 1 0x8694 5 6 (63107408756382) box36647_12_gram160 box36647_12_gram161
private theorem box36647_12_gram159_checked : box36647_12_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram158_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram159_run box36647_12_gram159_left_eq box36647_12_gram159_right_eq box36647_12_gram160_checked box36647_12_gram161_checked

private def box36647_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram158_right.bind (run row36647Orientation.signs 8 0x72548273749287427254827374928742725474927254749282a982a686a4a964925472547495a465426598649564))).map Grid.toRows)
private def box36647_12_gram164_run0 : Option (Grid 11) := box36647_12_gram164_run0Rows.map Grid.ofRows
private theorem box36647_12_gram164_run0_eq : (box36647_12_gram158_right.bind (run row36647Orientation.signs 8 0x72548273749287427254827374928742725474927254749282a982a686a4a964925472547495a465426598649564)) = box36647_12_gram164_run0 := by decide +kernel

private def box36647_12_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram164_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254827374928742725474927254749282a982a686a4))).map Grid.toRows)
private def box36647_12_gram164_run8 : Option (Grid 11) := box36647_12_gram164_run8Rows.map Grid.ofRows
private theorem box36647_12_gram164_run8_eq : (box36647_12_gram164_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254827374928742725474927254749282a982a686a4)) = box36647_12_gram164_run8 := by decide +kernel

private def box36647_12_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram164_run8.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492))).map Grid.toRows)
private def box36647_12_gram164_run16 : Option (Grid 11) := box36647_12_gram164_run16Rows.map Grid.ofRows
private theorem box36647_12_gram164_run16_eq : (box36647_12_gram164_run8.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492)) = box36647_12_gram164_run16 := by decide +kernel

private theorem box36647_12_gram164_run : box36647_12_gram158_right.bind (run row36647Orientation.signs 23 0x72548273749287427254827374928742725474927254749282a982a686a4a964925472547495a465426598649564) = box36647_12_gram164_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72548273749287427254827374928742725474927254749282a982a686a4a964925472547495a465426598649564 box36647_12_gram164_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72548273749287427254827374928742725474927254749282a982a686a4 box36647_12_gram164_run8_eq (box36647_12_gram164_run16_eq))

private def box36647_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram164_run16 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram164_left : Option (Grid 11) := box36647_12_gram164_leftRows.map Grid.ofRows
private theorem box36647_12_gram164_left_eq : splitChild? row36647Orientation.signs box36647_12_gram164_run16 0 0 5 6 (63107408756382) false = box36647_12_gram164_left := by decide +kernel

private def box36647_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram164_run16 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram164_right : Option (Grid 11) := box36647_12_gram164_rightRows.map Grid.ofRows
private theorem box36647_12_gram164_right_eq : splitChild? row36647Orientation.signs box36647_12_gram164_run16 0 0 5 6 (63107408756382) true = box36647_12_gram164_right := by decide +kernel

private def box36647_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram164_left.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465a2654265a16521659564715461546152))).map Grid.toRows)
private def box36647_12_gram165_run0 : Option (Grid 11) := box36647_12_gram165_run0Rows.map Grid.ofRows
private theorem box36647_12_gram165_run0_eq : (box36647_12_gram164_left.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465a2654265a16521659564715461546152)) = box36647_12_gram165_run0 := by decide +kernel

private def box36647_12_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram165_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465))).map Grid.toRows)
private def box36647_12_gram165_run8 : Option (Grid 11) := box36647_12_gram165_run8Rows.map Grid.ofRows
private theorem box36647_12_gram165_run8_eq : (box36647_12_gram165_run0.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465)) = box36647_12_gram165_run8 := by decide +kernel

private def box36647_12_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram165_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a9649254))).map Grid.toRows)
private def box36647_12_gram165_run16 : Option (Grid 11) := box36647_12_gram165_run16Rows.map Grid.ofRows
private theorem box36647_12_gram165_run16_eq : (box36647_12_gram165_run8.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a9649254)) = box36647_12_gram165_run16 := by decide +kernel

private def box36647_12_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram165_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a19041))).map Grid.toRows)
private def box36647_12_gram165_run24 : Option (Grid 11) := box36647_12_gram165_run24Rows.map Grid.ofRows
private theorem box36647_12_gram165_run24_eq : (box36647_12_gram165_run16.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a19041)) = box36647_12_gram165_run24 := by decide +kernel

private def box36647_12_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram165_run24.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a09898647254))).map Grid.toRows)
private def box36647_12_gram165_run32 : Option (Grid 11) := box36647_12_gram165_run32Rows.map Grid.ofRows
private theorem box36647_12_gram165_run32_eq : (box36647_12_gram165_run24.bind (run row36647Orientation.signs 8 0x8073809290729842874290a1702182a9a09898647254)) = box36647_12_gram165_run32 := by decide +kernel

private def box36647_12_gram165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram165_run32.bind (run row36647Orientation.signs 3 0x807380929072))).map Grid.toRows)
private def box36647_12_gram165_run40 : Option (Grid 11) := box36647_12_gram165_run40Rows.map Grid.ofRows
private theorem box36647_12_gram165_run40_eq : (box36647_12_gram165_run32.bind (run row36647Orientation.signs 3 0x807380929072)) = box36647_12_gram165_run40 := by decide +kernel

private theorem box36647_12_gram165_run : box36647_12_gram164_left.bind (run row36647Orientation.signs 43 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465a2654265a16521659564715461546152) = box36647_12_gram165_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465a2654265a16521659564715461546152 box36647_12_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465 box36647_12_gram165_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a9649254 box36647_12_gram165_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a19041 box36647_12_gram165_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x8073809290729842874290a1702182a9a09898647254 box36647_12_gram165_run32_eq (box36647_12_gram165_run40_eq)))))

def box36647_12_gram165 : Tree 11 := .close 43 0x8073809290729842874290a1702182a9a0989864725471547083827380737492874290a1904180417021327082a981a686a4a964925472549154a0626052405170215021a465a2654265a16521659564715461546152
private theorem box36647_12_gram165_checked : box36647_12_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram164_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram165_run (by decide +kernel)

private def box36647_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram164_right.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a165716521657654715461548273749261528742))).map Grid.toRows)
private def box36647_12_gram166_run0 : Option (Grid 11) := box36647_12_gram166_run0Rows.map Grid.ofRows
private theorem box36647_12_gram166_run0_eq : (box36647_12_gram164_right.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a165716521657654715461548273749261528742)) = box36647_12_gram166_run0 := by decide +kernel

private def box36647_12_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram166_run0.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a1657165))).map Grid.toRows)
private def box36647_12_gram166_run8 : Option (Grid 11) := box36647_12_gram166_run8Rows.map Grid.ofRows
private theorem box36647_12_gram166_run8_eq : (box36647_12_gram166_run0.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a1657165)) = box36647_12_gram166_run8 := by decide +kernel

private def box36647_12_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram166_run8.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021))).map Grid.toRows)
private def box36647_12_gram166_run16 : Option (Grid 11) := box36647_12_gram166_run16Rows.map Grid.ofRows
private theorem box36647_12_gram166_run16_eq : (box36647_12_gram166_run8.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021)) = box36647_12_gram166_run16 := by decide +kernel

private def box36647_12_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram166_run16.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a9649254725491548273))).map Grid.toRows)
private def box36647_12_gram166_run24 : Option (Grid 11) := box36647_12_gram166_run24Rows.map Grid.ofRows
private theorem box36647_12_gram166_run24_eq : (box36647_12_gram166_run16.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a9649254725491548273)) = box36647_12_gram166_run24 := by decide +kernel

private def box36647_12_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram166_run24.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a8))).map Grid.toRows)
private def box36647_12_gram166_run32 : Option (Grid 11) := box36647_12_gram166_run32Rows.map Grid.ofRows
private theorem box36647_12_gram166_run32_eq : (box36647_12_gram166_run24.bind (run row36647Orientation.signs 8 0x40a990a8a098407550747083807374929842874290418041702182a940a8)) = box36647_12_gram166_run32 := by decide +kernel

private def box36647_12_gram166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram166_run32.bind (run row36647Orientation.signs 7 0x40a990a8a0984075507470838073))).map Grid.toRows)
private def box36647_12_gram166_run40 : Option (Grid 11) := box36647_12_gram166_run40Rows.map Grid.ofRows
private theorem box36647_12_gram166_run40_eq : (box36647_12_gram166_run32.bind (run row36647Orientation.signs 7 0x40a990a8a0984075507470838073)) = box36647_12_gram166_run40 := by decide +kernel

private theorem box36647_12_gram166_run : box36647_12_gram164_right.bind (run row36647Orientation.signs 47 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a165716521657654715461548273749261528742) = box36647_12_gram166_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a165716521657654715461548273749261528742 box36647_12_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a1657165 box36647_12_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021 box36647_12_gram166_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a9649254725491548273 box36647_12_gram166_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x40a990a8a098407550747083807374929842874290418041702182a940a8 box36647_12_gram166_run32_eq (box36647_12_gram166_run40_eq)))))

def box36647_12_gram166 : Tree 11 := .close 47 0x40a990a8a098407550747083807374929842874290418041702182a940a881a6806586a4a96492547254915482738073a062605298428742854240517021502182a985a6a465a2654265a165716521657654715461548273749261528742
private theorem box36647_12_gram166_checked : box36647_12_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram164_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram166_run (by decide +kernel)

def box36647_12_gram164 : Tree 11 := .split 23 0x72548273749287427254827374928742725474927254749282a982a686a4a964925472547495a465426598649564 5 6 (63107408756382) box36647_12_gram165 box36647_12_gram166
private theorem box36647_12_gram164_checked : box36647_12_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram158_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram164_run box36647_12_gram164_left_eq box36647_12_gram164_right_eq box36647_12_gram165_checked box36647_12_gram166_checked

def box36647_12_gram158 : Tree 11 := .split 1 0x4251 4 6 (-187378836967209) box36647_12_gram159 box36647_12_gram164
private theorem box36647_12_gram158_checked : box36647_12_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram157_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram158_run box36647_12_gram158_left_eq box36647_12_gram158_right_eq box36647_12_gram159_checked box36647_12_gram164_checked

private def box36647_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram157_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram167_run0 : Option (Grid 11) := box36647_12_gram167_run0Rows.map Grid.ofRows
private theorem box36647_12_gram167_run0_eq : (box36647_12_gram157_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram167_run0 := by decide +kernel

private theorem box36647_12_gram167_run : box36647_12_gram157_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram167_run0 :=
  box36647_12_gram167_run0_eq

private def box36647_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram167_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram167_left : Option (Grid 11) := box36647_12_gram167_leftRows.map Grid.ofRows
private theorem box36647_12_gram167_left_eq : splitChild? row36647Orientation.signs box36647_12_gram167_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram167_left := by decide +kernel

private def box36647_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram167_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram167_right : Option (Grid 11) := box36647_12_gram167_rightRows.map Grid.ofRows
private theorem box36647_12_gram167_right_eq : splitChild? row36647Orientation.signs box36647_12_gram167_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram167_right := by decide +kernel

private def box36647_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram167_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram168_run0 : Option (Grid 11) := box36647_12_gram168_run0Rows.map Grid.ofRows
private theorem box36647_12_gram168_run0_eq : (box36647_12_gram167_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram168_run0 := by decide +kernel

private theorem box36647_12_gram168_run : box36647_12_gram167_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram168_run0 :=
  box36647_12_gram168_run0_eq

private def box36647_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram168_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram168_left : Option (Grid 11) := box36647_12_gram168_leftRows.map Grid.ofRows
private theorem box36647_12_gram168_left_eq : splitChild? row36647Orientation.signs box36647_12_gram168_run0 0 0 5 6 (63107408756382) false = box36647_12_gram168_left := by decide +kernel

private def box36647_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram168_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram168_right : Option (Grid 11) := box36647_12_gram168_rightRows.map Grid.ofRows
private theorem box36647_12_gram168_right_eq : splitChild? row36647Orientation.signs box36647_12_gram168_run0 0 0 5 6 (63107408756382) true = box36647_12_gram168_right := by decide +kernel

private def box36647_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram168_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a06260525042405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_12_gram169_run0 : Option (Grid 11) := box36647_12_gram169_run0Rows.map Grid.ofRows
private theorem box36647_12_gram169_run0_eq : (box36647_12_gram168_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a06260525042405150217495a465a2654265a165216595646154)) = box36647_12_gram169_run0 := by decide +kernel

private def box36647_12_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram169_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a0626052504240515021))).map Grid.toRows)
private def box36647_12_gram169_run8 : Option (Grid 11) := box36647_12_gram169_run8Rows.map Grid.ofRows
private theorem box36647_12_gram169_run8_eq : (box36647_12_gram169_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a0626052504240515021)) = box36647_12_gram169_run8 := by decide +kernel

private def box36647_12_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram169_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4))).map Grid.toRows)
private def box36647_12_gram169_run16 : Option (Grid 11) := box36647_12_gram169_run16Rows.map Grid.ofRows
private theorem box36647_12_gram169_run16_eq : (box36647_12_gram169_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4)) = box36647_12_gram169_run16 := by decide +kernel

private def box36647_12_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram169_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a9))).map Grid.toRows)
private def box36647_12_gram169_run24 : Option (Grid 11) := box36647_12_gram169_run24Rows.map Grid.ofRows
private theorem box36647_12_gram169_run24_eq : (box36647_12_gram169_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712072547083874280a974929072725470837492874282a9)) = box36647_12_gram169_run24 := by decide +kernel

private def box36647_12_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram169_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120725470838742))).map Grid.toRows)
private def box36647_12_gram169_run32 : Option (Grid 11) := box36647_12_gram169_run32Rows.map Grid.ofRows
private theorem box36647_12_gram169_run32_eq : (box36647_12_gram169_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120725470838742)) = box36647_12_gram169_run32 := by decide +kernel

private theorem box36647_12_gram169_run : box36647_12_gram168_left.bind (run row36647Orientation.signs 40 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a06260525042405150217495a465a2654265a165216595646154) = box36647_12_gram169_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a06260525042405150217495a465a2654265a165216595646154 box36647_12_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a0626052504240515021 box36647_12_gram169_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4 box36647_12_gram169_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x6594957474927451712072547083874280a974929072725470837492874282a9 box36647_12_gram169_run24_eq (box36647_12_gram169_run32_eq))))

def box36647_12_gram169 : Tree 11 := .close 40 0x6594957474927451712072547083874280a974929072725470837492874282a980a998647254749290a1904182a686a4a96492549154a06260525042405150217495a465a2654265a165216595646154
private theorem box36647_12_gram169_checked : box36647_12_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram169_run (by decide +kernel)

private def box36647_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram168_right.bind (run row36647Orientation.signs 8 0x7254749272547492986485a682a686a4925450217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_12_gram170_run0 : Option (Grid 11) := box36647_12_gram170_run0Rows.map Grid.ofRows
private theorem box36647_12_gram170_run0_eq : (box36647_12_gram168_right.bind (run row36647Orientation.signs 8 0x7254749272547492986485a682a686a4925450217495a465a26542652165956461546152)) = box36647_12_gram170_run0 := by decide +kernel

private def box36647_12_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram170_run0.bind (run row36647Orientation.signs 8 0x7254749272547492986485a682a686a492545021))).map Grid.toRows)
private def box36647_12_gram170_run8 : Option (Grid 11) := box36647_12_gram170_run8Rows.map Grid.ofRows
private theorem box36647_12_gram170_run8_eq : (box36647_12_gram170_run0.bind (run row36647Orientation.signs 8 0x7254749272547492986485a682a686a492545021)) = box36647_12_gram170_run8 := by decide +kernel

private def box36647_12_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram170_run8.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_12_gram170_run16 : Option (Grid 11) := box36647_12_gram170_run16Rows.map Grid.ofRows
private theorem box36647_12_gram170_run16_eq : (box36647_12_gram170_run8.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_12_gram170_run16 := by decide +kernel

private theorem box36647_12_gram170_run : box36647_12_gram168_right.bind (run row36647Orientation.signs 18 0x7254749272547492986485a682a686a4925450217495a465a26542652165956461546152) = box36647_12_gram170_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x7254749272547492986485a682a686a4925450217495a465a26542652165956461546152 box36647_12_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7254749272547492986485a682a686a492545021 box36647_12_gram170_run8_eq (box36647_12_gram170_run16_eq))

private def box36647_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram170_run16 0 0 4 5 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram170_left : Option (Grid 11) := box36647_12_gram170_leftRows.map Grid.ofRows
private theorem box36647_12_gram170_left_eq : splitChild? row36647Orientation.signs box36647_12_gram170_run16 0 0 4 5 (69320980166923) false = box36647_12_gram170_left := by decide +kernel

private def box36647_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram170_run16 0 0 4 5 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram170_right : Option (Grid 11) := box36647_12_gram170_rightRows.map Grid.ofRows
private theorem box36647_12_gram170_right_eq : splitChild? row36647Orientation.signs box36647_12_gram170_run16 0 0 4 5 (69320980166923) true = box36647_12_gram170_right := by decide +kernel

private def box36647_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram170_left.bind (run row36647Orientation.signs 8 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a6749542652165956492547254615442514051))).map Grid.toRows)
private def box36647_12_gram171_run0 : Option (Grid 11) := box36647_12_gram171_run0Rows.map Grid.ofRows
private theorem box36647_12_gram171_run0_eq : (box36647_12_gram170_left.bind (run row36647Orientation.signs 8 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a6749542652165956492547254615442514051)) = box36647_12_gram171_run0 := by decide +kernel

private def box36647_12_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram171_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a67495))).map Grid.toRows)
private def box36647_12_gram171_run8 : Option (Grid 11) := box36647_12_gram171_run8Rows.map Grid.ofRows
private theorem box36647_12_gram171_run8_eq : (box36647_12_gram171_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a67495)) = box36647_12_gram171_run8 := by decide +kernel

private def box36647_12_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram171_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749287428041702171209254725481547154))).map Grid.toRows)
private def box36647_12_gram171_run16 : Option (Grid 11) := box36647_12_gram171_run16Rows.map Grid.ofRows
private theorem box36647_12_gram171_run16_eq : (box36647_12_gram171_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749287428041702171209254725481547154)) = box36647_12_gram171_run16 := by decide +kernel

private def box36647_12_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram171_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_12_gram171_run24 : Option (Grid 11) := box36647_12_gram171_run24Rows.map Grid.ofRows
private theorem box36647_12_gram171_run24_eq : (box36647_12_gram171_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_12_gram171_run24 := by decide +kernel

private theorem box36647_12_gram171_run : box36647_12_gram170_left.bind (run row36647Orientation.signs 29 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a6749542652165956492547254615442514051) = box36647_12_gram171_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a6749542652165956492547254615442514051 box36647_12_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a67495 box36647_12_gram171_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547083749287428041702171209254725481547154 box36647_12_gram171_run16_eq (box36647_12_gram171_run24_eq)))

def box36647_12_gram171 : Tree 11 := .close 29 0x721072547154708374928742804170217120925472548154715470837492874240518041502181a6749542652165956492547254615442514051
private theorem box36647_12_gram171_checked : box36647_12_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram170_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram171_run (by decide +kernel)

private def box36647_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram170_right.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a16521659564925472546154749242514051))).map Grid.toRows)
private def box36647_12_gram172_run0 : Option (Grid 11) := box36647_12_gram172_run0Rows.map Grid.ofRows
private theorem box36647_12_gram172_run0_eq : (box36647_12_gram170_right.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a16521659564925472546154749242514051)) = box36647_12_gram172_run0 := by decide +kernel

private def box36647_12_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run0.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a165))).map Grid.toRows)
private def box36647_12_gram172_run8 : Option (Grid 11) := box36647_12_gram172_run8Rows.map Grid.ofRows
private theorem box36647_12_gram172_run8_eq : (box36647_12_gram172_run0.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a165)) = box36647_12_gram172_run8 := by decide +kernel

private def box36647_12_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run8.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a062605287425042))).map Grid.toRows)
private def box36647_12_gram172_run16 : Option (Grid 11) := box36647_12_gram172_run16Rows.map Grid.ofRows
private theorem box36647_12_gram172_run16_eq : (box36647_12_gram172_run8.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a062605287425042)) = box36647_12_gram172_run16 := by decide +kernel

private def box36647_12_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run16.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a9649254))).map Grid.toRows)
private def box36647_12_gram172_run24 : Option (Grid 11) := box36647_12_gram172_run24Rows.map Grid.ofRows
private theorem box36647_12_gram172_run24_eq : (box36647_12_gram172_run16.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a9649254)) = box36647_12_gram172_run24 := by decide +kernel

private def box36647_12_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run24.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a1))).map Grid.toRows)
private def box36647_12_gram172_run32 : Option (Grid 11) := box36647_12_gram172_run32Rows.map Grid.ofRows
private theorem box36647_12_gram172_run32_eq : (box36647_12_gram172_run24.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097725471547054708374929072874290a1)) = box36647_12_gram172_run32 := by decide +kernel

private def box36647_12_gram172_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run32.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097))).map Grid.toRows)
private def box36647_12_gram172_run40 : Option (Grid 11) := box36647_12_gram172_run40Rows.map Grid.ofRows
private theorem box36647_12_gram172_run40_eq : (box36647_12_gram172_run32.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051327071205097)) = box36647_12_gram172_run40 := by decide +kernel

private def box36647_12_gram172_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram172_run40.bind (run row36647Orientation.signs 3 0x704343824372))).map Grid.toRows)
private def box36647_12_gram172_run48 : Option (Grid 11) := box36647_12_gram172_run48Rows.map Grid.ofRows
private theorem box36647_12_gram172_run48_eq : (box36647_12_gram172_run40.bind (run row36647Orientation.signs 3 0x704343824372)) = box36647_12_gram172_run48 := by decide +kernel

private theorem box36647_12_gram172_run : box36647_12_gram170_right.bind (run row36647Orientation.signs 51 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a16521659564925472546154749242514051) = box36647_12_gram172_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a16521659564925472546154749242514051 box36647_12_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a165 box36647_12_gram172_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a062605287425042 box36647_12_gram172_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a9649254 box36647_12_gram172_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x70434382437240727042407174514051327071205097725471547054708374929072874290a1 box36647_12_gram172_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x70434382437240727042407174514051327071205097 box36647_12_gram172_run40_eq (box36647_12_gram172_run48_eq))))))

def box36647_12_gram172 : Tree 11 := .close 51 0x70434382437240727042407174514051327071205097725471547054708374929072874290a140519041804182a981a686a4a96492547254915470837492a06260528742504240518041502181a67495a4654265a16521659564925472546154749242514051
private theorem box36647_12_gram172_checked : box36647_12_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram170_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram172_run (by decide +kernel)

def box36647_12_gram170 : Tree 11 := .split 18 0x7254749272547492986485a682a686a4925450217495a465a26542652165956461546152 4 5 (69320980166923) box36647_12_gram171 box36647_12_gram172
private theorem box36647_12_gram170_checked : box36647_12_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram170_run box36647_12_gram170_left_eq box36647_12_gram170_right_eq box36647_12_gram171_checked box36647_12_gram172_checked

def box36647_12_gram168 : Tree 11 := .split 1 0x8694 5 6 (63107408756382) box36647_12_gram169 box36647_12_gram170
private theorem box36647_12_gram168_checked : box36647_12_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram167_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram168_run box36647_12_gram168_left_eq box36647_12_gram168_right_eq box36647_12_gram169_checked box36647_12_gram170_checked

private def box36647_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram167_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474929254915440515021749542652165a964986495646154))).map Grid.toRows)
private def box36647_12_gram173_run0 : Option (Grid 11) := box36647_12_gram173_run0Rows.map Grid.ofRows
private theorem box36647_12_gram173_run0_eq : (box36647_12_gram167_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474929254915440515021749542652165a964986495646154)) = box36647_12_gram173_run0 := by decide +kernel

private def box36647_12_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram173_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492925491544051))).map Grid.toRows)
private def box36647_12_gram173_run8 : Option (Grid 11) := box36647_12_gram173_run8Rows.map Grid.ofRows
private theorem box36647_12_gram173_run8_eq : (box36647_12_gram173_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492925491544051)) = box36647_12_gram173_run8 := by decide +kernel

private def box36647_12_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram173_run8.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_12_gram173_run16 : Option (Grid 11) := box36647_12_gram173_run16Rows.map Grid.ofRows
private theorem box36647_12_gram173_run16_eq : (box36647_12_gram173_run8.bind (run row36647Orientation.signs 1 0x7254)) = box36647_12_gram173_run16 := by decide +kernel

private theorem box36647_12_gram173_run : box36647_12_gram167_right.bind (run row36647Orientation.signs 17 0x7254749272547492725474929254915440515021749542652165a964986495646154) = box36647_12_gram173_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x7254749272547492725474929254915440515021749542652165a964986495646154 box36647_12_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x725474927254749272547492925491544051 box36647_12_gram173_run8_eq (box36647_12_gram173_run16_eq))

private def box36647_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram173_run16 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram173_left : Option (Grid 11) := box36647_12_gram173_leftRows.map Grid.ofRows
private theorem box36647_12_gram173_left_eq : splitChild? row36647Orientation.signs box36647_12_gram173_run16 0 0 5 6 (63107408756382) false = box36647_12_gram173_left := by decide +kernel

private def box36647_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram173_run16 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram173_right : Option (Grid 11) := box36647_12_gram173_rightRows.map Grid.ofRows
private theorem box36647_12_gram173_right_eq : splitChild? row36647Orientation.signs box36647_12_gram173_run16 0 0 5 6 (63107408756382) true = box36647_12_gram173_right := by decide +kernel

private def box36647_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram173_left.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a2654265a165716521659564765461546152))).map Grid.toRows)
private def box36647_12_gram174_run0 : Option (Grid 11) := box36647_12_gram174_run0Rows.map Grid.ofRows
private theorem box36647_12_gram174_run0_eq : (box36647_12_gram173_left.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a2654265a165716521659564765461546152)) = box36647_12_gram174_run0 := by decide +kernel

private def box36647_12_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram174_run0.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a265))).map Grid.toRows)
private def box36647_12_gram174_run8 : Option (Grid 11) := box36647_12_gram174_run8Rows.map Grid.ofRows
private theorem box36647_12_gram174_run8_eq : (box36647_12_gram174_run0.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a265)) = box36647_12_gram174_run8 := by decide +kernel

private def box36647_12_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram174_run8.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154))).map Grid.toRows)
private def box36647_12_gram174_run16 : Option (Grid 11) := box36647_12_gram174_run16Rows.map Grid.ofRows
private theorem box36647_12_gram174_run16_eq : (box36647_12_gram174_run8.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154)) = box36647_12_gram174_run16 := by decide +kernel

private def box36647_12_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram174_run16.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a19041))).map Grid.toRows)
private def box36647_12_gram174_run24 : Option (Grid 11) := box36647_12_gram174_run24Rows.map Grid.ofRows
private theorem box36647_12_gram174_run24_eq : (box36647_12_gram174_run16.bind (run row36647Orientation.signs 8 0x407550747083874282a980a9a098807374929842874290a19041)) = box36647_12_gram174_run24 := by decide +kernel

private def box36647_12_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram174_run24.bind (run row36647Orientation.signs 5 0x407550747083874282a9))).map Grid.toRows)
private def box36647_12_gram174_run32 : Option (Grid 11) := box36647_12_gram174_run32Rows.map Grid.ofRows
private theorem box36647_12_gram174_run32_eq : (box36647_12_gram174_run24.bind (run row36647Orientation.signs 5 0x407550747083874282a9)) = box36647_12_gram174_run32 := by decide +kernel

private theorem box36647_12_gram174_run : box36647_12_gram173_left.bind (run row36647Orientation.signs 37 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a2654265a165716521659564765461546152) = box36647_12_gram174_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a2654265a165716521659564765461546152 box36647_12_gram174_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a265 box36647_12_gram174_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154 box36647_12_gram174_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x407550747083874282a980a9a098807374929842874290a19041 box36647_12_gram174_run24_eq (box36647_12_gram174_run32_eq))))

def box36647_12_gram174 : Tree 11 := .close 37 0x407550747083874282a980a9a098807374929842874290a190418041702182a9a9649254725491547154a06260524051502182a681a6a465a2654265a165716521659564765461546152
private theorem box36647_12_gram174_checked : box36647_12_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram173_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram174_run (by decide +kernel)

private def box36647_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram173_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a165716521658194956491647654715461547492a06261526052))).map Grid.toRows)
private def box36647_12_gram175_run0 : Option (Grid 11) := box36647_12_gram175_run0Rows.map Grid.ofRows
private theorem box36647_12_gram175_run0_eq : (box36647_12_gram173_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a165716521658194956491647654715461547492a06261526052)) = box36647_12_gram175_run0 := by decide +kernel

private def box36647_12_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram175_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a1657165216581949564))).map Grid.toRows)
private def box36647_12_gram175_run8 : Option (Grid 11) := box36647_12_gram175_run8Rows.map Grid.ofRows
private theorem box36647_12_gram175_run8_eq : (box36647_12_gram175_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a1657165216581949564)) = box36647_12_gram175_run8 := by decide +kernel

private def box36647_12_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram175_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6))).map Grid.toRows)
private def box36647_12_gram175_run16 : Option (Grid 11) := box36647_12_gram175_run16Rows.map Grid.ofRows
private theorem box36647_12_gram175_run16_eq : (box36647_12_gram175_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6)) = box36647_12_gram175_run16 := by decide +kernel

private def box36647_12_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram175_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1))).map Grid.toRows)
private def box36647_12_gram175_run24 : Option (Grid 11) := box36647_12_gram175_run24Rows.map Grid.ofRows
private theorem box36647_12_gram175_run24_eq : (box36647_12_gram175_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1)) = box36647_12_gram175_run24 := by decide +kernel

private def box36647_12_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram175_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a9649254))).map Grid.toRows)
private def box36647_12_gram175_run32 : Option (Grid 11) := box36647_12_gram175_run32Rows.map Grid.ofRows
private theorem box36647_12_gram175_run32_eq : (box36647_12_gram175_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a09880739842874290a1821082a980a9a084a9649254)) = box36647_12_gram175_run32 := by decide +kernel

private def box36647_12_gram175_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram175_run32.bind (run row36647Orientation.signs 6 0x40a990a840a8a09880739842))).map Grid.toRows)
private def box36647_12_gram175_run40 : Option (Grid 11) := box36647_12_gram175_run40Rows.map Grid.ofRows
private theorem box36647_12_gram175_run40_eq : (box36647_12_gram175_run32.bind (run row36647Orientation.signs 6 0x40a990a840a8a09880739842)) = box36647_12_gram175_run40 := by decide +kernel

private theorem box36647_12_gram175_run : box36647_12_gram173_right.bind (run row36647Orientation.signs 46 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a165716521658194956491647654715461547492a06261526052) = box36647_12_gram175_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a165716521658194956491647654715461547492a06261526052 box36647_12_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a1657165216581949564 box36647_12_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6 box36647_12_gram175_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1 box36647_12_gram175_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40a990a840a8a09880739842874290a1821082a980a9a084a9649254 box36647_12_gram175_run32_eq (box36647_12_gram175_run40_eq)))))

def box36647_12_gram175 : Tree 11 := .close 46 0x40a990a840a8a09880739842874290a1821082a980a9a084a96492547254905470548073a0626052874290a1405195419041a0217021502182a681a6a465a2654265a165716521658194956491647654715461547492a06261526052
private theorem box36647_12_gram175_checked : box36647_12_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram175_run (by decide +kernel)

def box36647_12_gram173 : Tree 11 := .split 17 0x7254749272547492725474929254915440515021749542652165a964986495646154 5 6 (63107408756382) box36647_12_gram174 box36647_12_gram175
private theorem box36647_12_gram173_checked : box36647_12_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram167_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram173_run box36647_12_gram173_left_eq box36647_12_gram173_right_eq box36647_12_gram174_checked box36647_12_gram175_checked

def box36647_12_gram167 : Tree 11 := .split 1 0x4251 4 6 (-187378836967209) box36647_12_gram168 box36647_12_gram173
private theorem box36647_12_gram167_checked : box36647_12_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram157_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram167_run box36647_12_gram167_left_eq box36647_12_gram167_right_eq box36647_12_gram168_checked box36647_12_gram173_checked

def box36647_12_gram157 : Tree 11 := .split 3 0x21a6a2656154 4 5 (63107408756382) box36647_12_gram158 box36647_12_gram167
theorem box36647_12_gram157_checked : box36647_12_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram156_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram157_run box36647_12_gram157_left_eq box36647_12_gram157_right_eq box36647_12_gram158_checked box36647_12_gram167_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

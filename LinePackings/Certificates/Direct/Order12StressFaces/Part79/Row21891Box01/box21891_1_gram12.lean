module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box01.Bounds

/-! # Gram checks for row 21891 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram0_right.bind (run row21891Orientation.signs 10 0x8271213032102153213032102153213032102153))).map Grid.toRows)
private def box21891_1_gram12_run0 : Option (Grid 12) := box21891_1_gram12_run0Rows.map Grid.ofRows
private theorem box21891_1_gram12_run0_eq : (box21891_1_gram0_right.bind (run row21891Orientation.signs 10 0x8271213032102153213032102153213032102153)) = box21891_1_gram12_run0 := by decide +kernel

private theorem box21891_1_gram12_run : box21891_1_gram0_right.bind (run row21891Orientation.signs 10 0x8271213032102153213032102153213032102153) = box21891_1_gram12_run0 :=
  box21891_1_gram12_run0_eq

private def box21891_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram12_run0 0 0 2 4 (-59695602863067) false).map Grid.toRows)
private def box21891_1_gram12_left : Option (Grid 12) := box21891_1_gram12_leftRows.map Grid.ofRows
private theorem box21891_1_gram12_left_eq : splitChild? row21891Orientation.signs box21891_1_gram12_run0 0 0 2 4 (-59695602863067) false = box21891_1_gram12_left := by decide +kernel

private def box21891_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram12_run0 0 0 2 4 (-59695602863067) true).map Grid.toRows)
private def box21891_1_gram12_right : Option (Grid 12) := box21891_1_gram12_rightRows.map Grid.ofRows
private theorem box21891_1_gram12_right_eq : splitChild? row21891Orientation.signs box21891_1_gram12_run0 0 0 2 4 (-59695602863067) true = box21891_1_gram12_right := by decide +kernel

private def box21891_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram12_left.bind (run row21891Orientation.signs 2 0x70647642))).map Grid.toRows)
private def box21891_1_gram13_run0 : Option (Grid 12) := box21891_1_gram13_run0Rows.map Grid.ofRows
private theorem box21891_1_gram13_run0_eq : (box21891_1_gram12_left.bind (run row21891Orientation.signs 2 0x70647642)) = box21891_1_gram13_run0 := by decide +kernel

private theorem box21891_1_gram13_run : box21891_1_gram12_left.bind (run row21891Orientation.signs 2 0x70647642) = box21891_1_gram13_run0 :=
  box21891_1_gram13_run0_eq

private def box21891_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram13_run0 0 0 1 2 (77388515825662) false).map Grid.toRows)
private def box21891_1_gram13_left : Option (Grid 12) := box21891_1_gram13_leftRows.map Grid.ofRows
private theorem box21891_1_gram13_left_eq : splitChild? row21891Orientation.signs box21891_1_gram13_run0 0 0 1 2 (77388515825662) false = box21891_1_gram13_left := by decide +kernel

private def box21891_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram13_run0 0 0 1 2 (77388515825662) true).map Grid.toRows)
private def box21891_1_gram13_right : Option (Grid 12) := box21891_1_gram13_rightRows.map Grid.ofRows
private theorem box21891_1_gram13_right_eq : splitChild? row21891Orientation.signs box21891_1_gram13_run0 0 0 1 2 (77388515825662) true = box21891_1_gram13_right := by decide +kernel

private def box21891_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram13_left.bind (run row21891Orientation.signs 13 0x2153532132102153532195303210215343818421532150213210))).map Grid.toRows)
private def box21891_1_gram14_run0 : Option (Grid 12) := box21891_1_gram14_run0Rows.map Grid.ofRows
private theorem box21891_1_gram14_run0_eq : (box21891_1_gram13_left.bind (run row21891Orientation.signs 13 0x2153532132102153532195303210215343818421532150213210)) = box21891_1_gram14_run0 := by decide +kernel

private theorem box21891_1_gram14_run : box21891_1_gram13_left.bind (run row21891Orientation.signs 13 0x2153532132102153532195303210215343818421532150213210) = box21891_1_gram14_run0 :=
  box21891_1_gram14_run0_eq

private def box21891_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram14_run0 0 0 2 4 (-82203037179780) false).map Grid.toRows)
private def box21891_1_gram14_left : Option (Grid 12) := box21891_1_gram14_leftRows.map Grid.ofRows
private theorem box21891_1_gram14_left_eq : splitChild? row21891Orientation.signs box21891_1_gram14_run0 0 0 2 4 (-82203037179780) false = box21891_1_gram14_left := by decide +kernel

private def box21891_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram14_run0 0 0 2 4 (-82203037179780) true).map Grid.toRows)
private def box21891_1_gram14_right : Option (Grid 12) := box21891_1_gram14_rightRows.map Grid.ofRows
private theorem box21891_1_gram14_right_eq : splitChild? row21891Orientation.signs box21891_1_gram14_run0 0 0 2 4 (-82203037179780) true = box21891_1_gram14_right := by decide +kernel

private def box21891_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram14_left.bind (run row21891Orientation.signs 17 0x94607164617240517164614254324351a051617260727642a142a042704254324321))).map Grid.toRows)
private def box21891_1_gram15_run0 : Option (Grid 12) := box21891_1_gram15_run0Rows.map Grid.ofRows
private theorem box21891_1_gram15_run0_eq : (box21891_1_gram14_left.bind (run row21891Orientation.signs 17 0x94607164617240517164614254324351a051617260727642a142a042704254324321)) = box21891_1_gram15_run0 := by decide +kernel

private theorem box21891_1_gram15_run : box21891_1_gram14_left.bind (run row21891Orientation.signs 17 0x94607164617240517164614254324351a051617260727642a142a042704254324321) = box21891_1_gram15_run0 :=
  box21891_1_gram15_run0_eq

private def box21891_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram15_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21891_1_gram15_left : Option (Grid 12) := box21891_1_gram15_leftRows.map Grid.ofRows
private theorem box21891_1_gram15_left_eq : splitChild? row21891Orientation.signs box21891_1_gram15_run0 0 0 1 2 (61636226976986) false = box21891_1_gram15_left := by decide +kernel

private def box21891_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram15_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21891_1_gram15_right : Option (Grid 12) := box21891_1_gram15_rightRows.map Grid.ofRows
private theorem box21891_1_gram15_right_eq : splitChild? row21891Orientation.signs box21891_1_gram15_run0 0 0 1 2 (61636226976986) true = box21891_1_gram15_right := by decide +kernel

private def box21891_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram15_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a96094607164a05421539043617254328132827143513251405154318521542153214321))).map Grid.toRows)
private def box21891_1_gram16_run0 : Option (Grid 12) := box21891_1_gram16_run0Rows.map Grid.ofRows
private theorem box21891_1_gram16_run0_eq : (box21891_1_gram15_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a96094607164a05421539043617254328132827143513251405154318521542153214321)) = box21891_1_gram16_run0 := by decide +kernel

private theorem box21891_1_gram16_run : box21891_1_gram15_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a96094607164a05421539043617254328132827143513251405154318521542153214321) = box21891_1_gram16_run0 :=
  box21891_1_gram16_run0_eq

def box21891_1_gram16 : Tree 12 := .close 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a96094607164a05421539043617254328132827143513251405154318521542153214321
private theorem box21891_1_gram16_checked : box21891_1_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram16_run (by decide +kernel)

private def box21891_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram15_right.bind (run row21891Orientation.signs 32 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240924071649143617260729762853281328271a051a82170219460a24092407164a354924390436172a342a1426142813282714051a34154215321432150213210))).map Grid.toRows)
private def box21891_1_gram17_run0 : Option (Grid 12) := box21891_1_gram17_run0Rows.map Grid.ofRows
private theorem box21891_1_gram17_run0_eq : (box21891_1_gram15_right.bind (run row21891Orientation.signs 32 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240924071649143617260729762853281328271a051a82170219460a24092407164a354924390436172a342a1426142813282714051a34154215321432150213210)) = box21891_1_gram17_run0 := by decide +kernel

private def box21891_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram17_run0.bind (run row21891Orientation.signs 32 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240))).map Grid.toRows)
private def box21891_1_gram17_run32 : Option (Grid 12) := box21891_1_gram17_run32Rows.map Grid.ofRows
private theorem box21891_1_gram17_run32_eq : (box21891_1_gram17_run0.bind (run row21891Orientation.signs 32 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240)) = box21891_1_gram17_run32 := by decide +kernel

private def box21891_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram17_run32.bind (run row21891Orientation.signs 17 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b87164))).map Grid.toRows)
private def box21891_1_gram17_run64 : Option (Grid 12) := box21891_1_gram17_run64Rows.map Grid.ofRows
private theorem box21891_1_gram17_run64_eq : (box21891_1_gram17_run32.bind (run row21891Orientation.signs 17 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b87164)) = box21891_1_gram17_run64 := by decide +kernel

private theorem box21891_1_gram17_run : box21891_1_gram15_right.bind (run row21891Orientation.signs 81 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240924071649143617260729762853281328271a051a82170219460a24092407164a354924390436172a342a1426142813282714051a34154215321432150213210) = box21891_1_gram17_run64 :=
  run_from_eq row21891Orientation.signs 32 49 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240924071649143617260729762853281328271a051a82170219460a24092407164a354924390436172a342a1426142813282714051a34154215321432150213210 box21891_1_gram17_run0_eq (run_from_eq row21891Orientation.signs 32 17 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240 box21891_1_gram17_run32_eq (box21891_1_gram17_run64_eq))

def box21891_1_gram17 : Tree 12 := .close 81 0xa8b9a9b8a974a753a38297627532978198718271a8517321946098baa8b9a9b8716492839083617260729762853281328032978198718271a8517021a940924098baa8b9a9b87164928391436172976285328132978198718271a8519460a940a240924071649143617260729762853281328271a051a82170219460a24092407164a354924390436172a342a1426142813282714051a34154215321432150213210
private theorem box21891_1_gram17_checked : box21891_1_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram17_run (by decide +kernel)

def box21891_1_gram15 : Tree 12 := .split 17 0x94607164617240517164614254324351a051617260727642a142a042704254324321 1 2 (61636226976986) box21891_1_gram16 box21891_1_gram17
private theorem box21891_1_gram15_checked : box21891_1_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram15_run box21891_1_gram15_left_eq box21891_1_gram15_right_eq box21891_1_gram16_checked box21891_1_gram17_checked

private def box21891_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram14_right.bind (run row21891Orientation.signs 32 0xb6a9a9b69460a940b6a990439460a9409043a0654351a0514051654194607164a154904361425432435140519460617260727642a042704254324051543154214321))).map Grid.toRows)
private def box21891_1_gram18_run0 : Option (Grid 12) := box21891_1_gram18_run0Rows.map Grid.ofRows
private theorem box21891_1_gram18_run0_eq : (box21891_1_gram14_right.bind (run row21891Orientation.signs 32 0xb6a9a9b69460a940b6a990439460a9409043a0654351a0514051654194607164a154904361425432435140519460617260727642a042704254324051543154214321)) = box21891_1_gram18_run0 := by decide +kernel

private def box21891_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram18_run0.bind (run row21891Orientation.signs 1 0xb6a9))).map Grid.toRows)
private def box21891_1_gram18_run32 : Option (Grid 12) := box21891_1_gram18_run32Rows.map Grid.ofRows
private theorem box21891_1_gram18_run32_eq : (box21891_1_gram18_run0.bind (run row21891Orientation.signs 1 0xb6a9)) = box21891_1_gram18_run32 := by decide +kernel

private theorem box21891_1_gram18_run : box21891_1_gram14_right.bind (run row21891Orientation.signs 33 0xb6a9a9b69460a940b6a990439460a9409043a0654351a0514051654194607164a154904361425432435140519460617260727642a042704254324051543154214321) = box21891_1_gram18_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0xb6a9a9b69460a940b6a990439460a9409043a0654351a0514051654194607164a154904361425432435140519460617260727642a042704254324051543154214321 box21891_1_gram18_run0_eq (box21891_1_gram18_run32_eq)

private def box21891_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram18_run32 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21891_1_gram18_left : Option (Grid 12) := box21891_1_gram18_leftRows.map Grid.ofRows
private theorem box21891_1_gram18_left_eq : splitChild? row21891Orientation.signs box21891_1_gram18_run32 0 0 1 2 (61636226976986) false = box21891_1_gram18_left := by decide +kernel

private def box21891_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram18_run32 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21891_1_gram18_right : Option (Grid 12) := box21891_1_gram18_rightRows.map Grid.ofRows
private theorem box21891_1_gram18_right_eq : splitChild? row21891Orientation.signs box21891_1_gram18_run32 0 0 1 2 (61636226976986) true = box21891_1_gram18_right := by decide +kernel

private def box21891_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram18_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a86586749853954385328432827143516541543154215321432194602150a940a640321098baa865a06586747164a054215360726142853284325432813282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21891_1_gram19_run0 : Option (Grid 12) := box21891_1_gram19_run0Rows.map Grid.ofRows
private theorem box21891_1_gram19_run0_eq : (box21891_1_gram18_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a86586749853954385328432827143516541543154215321432194602150a940a640321098baa865a06586747164a054215360726142853284325432813282714351325140516541543154215321432170215021)) = box21891_1_gram19_run0 := by decide +kernel

private def box21891_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram19_run0.bind (run row21891Orientation.signs 12 0xa8b9a9b8a865867498539543853284328271435165415431))).map Grid.toRows)
private def box21891_1_gram19_run32 : Option (Grid 12) := box21891_1_gram19_run32Rows.map Grid.ofRows
private theorem box21891_1_gram19_run32_eq : (box21891_1_gram19_run0.bind (run row21891Orientation.signs 12 0xa8b9a9b8a865867498539543853284328271435165415431)) = box21891_1_gram19_run32 := by decide +kernel

private theorem box21891_1_gram19_run : box21891_1_gram18_left.bind (run row21891Orientation.signs 44 0xa8b9a9b8a86586749853954385328432827143516541543154215321432194602150a940a640321098baa865a06586747164a054215360726142853284325432813282714351325140516541543154215321432170215021) = box21891_1_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0xa8b9a9b8a86586749853954385328432827143516541543154215321432194602150a940a640321098baa865a06586747164a054215360726142853284325432813282714351325140516541543154215321432170215021 box21891_1_gram19_run0_eq (box21891_1_gram19_run32_eq)

def box21891_1_gram19 : Tree 12 := .close 44 0xa8b9a9b8a86586749853954385328432827143516541543154215321432194602150a940a640321098baa865a06586747164a054215360726142853284325432813282714351325140516541543154215321432170215021
private theorem box21891_1_gram19_checked : box21891_1_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram19_run (by decide +kernel)

private def box21891_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram18_right.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a94092408430b6a9a9b6a265a0659243904381328032827165419460a940b6a9a9b6a0657164a154a054904363727342a142614240516541542173215321432150213210))).map Grid.toRows)
private def box21891_1_gram20_run0 : Option (Grid 12) := box21891_1_gram20_run0Rows.map Grid.ofRows
private theorem box21891_1_gram20_run0_eq : (box21891_1_gram18_right.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a94092408430b6a9a9b6a265a0659243904381328032827165419460a940b6a9a9b6a0657164a154a054904363727342a142614240516541542173215321432150213210)) = box21891_1_gram20_run0 := by decide +kernel

private def box21891_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram20_run0.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a9409240))).map Grid.toRows)
private def box21891_1_gram20_run32 : Option (Grid 12) := box21891_1_gram20_run32Rows.map Grid.ofRows
private theorem box21891_1_gram20_run32_eq : (box21891_1_gram20_run0.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a9409240)) = box21891_1_gram20_run32 := by decide +kernel

private def box21891_1_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram20_run32.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9))).map Grid.toRows)
private def box21891_1_gram20_run64 : Option (Grid 12) := box21891_1_gram20_run64Rows.map Grid.ofRows
private theorem box21891_1_gram20_run64_eq : (box21891_1_gram20_run32.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9)) = box21891_1_gram20_run64 := by decide +kernel

private def box21891_1_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram20_run64.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a08681329871))).map Grid.toRows)
private def box21891_1_gram20_run96 : Option (Grid 12) := box21891_1_gram20_run96Rows.map Grid.ofRows
private theorem box21891_1_gram20_run96_eq : (box21891_1_gram20_run64.bind (run row21891Orientation.signs 32 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a08681329871)) = box21891_1_gram20_run96 := by decide +kernel

private def box21891_1_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram20_run96.bind (run row21891Orientation.signs 6 0x85baa8b9b5a9a9b8b58686a5))).map Grid.toRows)
private def box21891_1_gram20_run128 : Option (Grid 12) := box21891_1_gram20_run128Rows.map Grid.ofRows
private theorem box21891_1_gram20_run128_eq : (box21891_1_gram20_run96.bind (run row21891Orientation.signs 6 0x85baa8b9b5a9a9b8b58686a5)) = box21891_1_gram20_run128 := by decide +kernel

private theorem box21891_1_gram20_run : box21891_1_gram18_right.bind (run row21891Orientation.signs 134 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a94092408430b6a9a9b6a265a0659243904381328032827165419460a940b6a9a9b6a0657164a154a054904363727342a142614240516541542173215321432150213210) = box21891_1_gram20_run128 :=
  run_from_eq row21891Orientation.signs 32 102 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a94092408430b6a9a9b6a265a0659243904381328032827165419460a940b6a9a9b6a0657164a154a054904363727342a142614240516541542173215321432150213210 box21891_1_gram20_run0_eq (run_from_eq row21891Orientation.signs 32 70 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a9409240 box21891_1_gram20_run32_eq (run_from_eq row21891Orientation.signs 32 38 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9 box21891_1_gram20_run64_eq (run_from_eq row21891Orientation.signs 32 6 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a08681329871 box21891_1_gram20_run96_eq (box21891_1_gram20_run128_eq))))

def box21891_1_gram20 : Tree 12 := .close 134 0x85baa8b9b5a9a9b8b58686a5a86585a49583869098baa8b9b6a9a9b8a86586939871a940951098baa8b9a9b8a0868674918385328432813298718271a821a94098baa8b9a9b8a086813298718271a821a94098baa8b9a9b8a08686748432813298718271a821843098baa8b9a9b6813298718271a821802198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b6813298718271a82198baa8b9b6a9a9b69762813298718271a821a940924098bab6a9a9b6a8658674914397628532843281328271a8219460a94092408430b6a9a9b6a265a0659243904381328032827165419460a940b6a9a9b6a0657164a154a054904363727342a142614240516541542173215321432150213210
private theorem box21891_1_gram20_checked : box21891_1_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram20_run (by decide +kernel)

def box21891_1_gram18 : Tree 12 := .split 33 0xb6a9a9b69460a940b6a990439460a9409043a0654351a0514051654194607164a154904361425432435140519460617260727642a042704254324051543154214321 1 2 (61636226976986) box21891_1_gram19 box21891_1_gram20
private theorem box21891_1_gram18_checked : box21891_1_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram18_run box21891_1_gram18_left_eq box21891_1_gram18_right_eq box21891_1_gram19_checked box21891_1_gram20_checked

def box21891_1_gram14 : Tree 12 := .split 13 0x2153532132102153532195303210215343818421532150213210 2 4 (-82203037179780) box21891_1_gram15 box21891_1_gram18
private theorem box21891_1_gram14_checked : box21891_1_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram14_run box21891_1_gram14_left_eq box21891_1_gram14_right_eq box21891_1_gram15_checked box21891_1_gram18_checked

private def box21891_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram13_right.bind (run row21891Orientation.signs 20 0x753254328271a051823173215321432150213210213032104372a34121303210a142432121303210))).map Grid.toRows)
private def box21891_1_gram21_run0 : Option (Grid 12) := box21891_1_gram21_run0Rows.map Grid.ofRows
private theorem box21891_1_gram21_run0_eq : (box21891_1_gram13_right.bind (run row21891Orientation.signs 20 0x753254328271a051823173215321432150213210213032104372a34121303210a142432121303210)) = box21891_1_gram21_run0 := by decide +kernel

private theorem box21891_1_gram21_run : box21891_1_gram13_right.bind (run row21891Orientation.signs 20 0x753254328271a051823173215321432150213210213032104372a34121303210a142432121303210) = box21891_1_gram21_run0 :=
  box21891_1_gram21_run0_eq

private def box21891_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram21_run0 0 0 2 4 (-82203037179780) false).map Grid.toRows)
private def box21891_1_gram21_left : Option (Grid 12) := box21891_1_gram21_leftRows.map Grid.ofRows
private theorem box21891_1_gram21_left_eq : splitChild? row21891Orientation.signs box21891_1_gram21_run0 0 0 2 4 (-82203037179780) false = box21891_1_gram21_left := by decide +kernel

private def box21891_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram21_run0 0 0 2 4 (-82203037179780) true).map Grid.toRows)
private def box21891_1_gram21_right : Option (Grid 12) := box21891_1_gram21_rightRows.map Grid.ofRows
private theorem box21891_1_gram21_right_eq : splitChild? row21891Orientation.signs box21891_1_gram21_run0 0 0 2 4 (-82203037179780) true = box21891_1_gram21_right := by decide +kernel

private def box21891_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram21_left.bind (run row21891Orientation.signs 14 0xb6a9a9b6b6a9a940a051946060727642a142a042704240314321a240))).map Grid.toRows)
private def box21891_1_gram22_run0 : Option (Grid 12) := box21891_1_gram22_run0Rows.map Grid.ofRows
private theorem box21891_1_gram22_run0_eq : (box21891_1_gram21_left.bind (run row21891Orientation.signs 14 0xb6a9a9b6b6a9a940a051946060727642a142a042704240314321a240)) = box21891_1_gram22_run0 := by decide +kernel

private theorem box21891_1_gram22_run : box21891_1_gram21_left.bind (run row21891Orientation.signs 14 0xb6a9a9b6b6a9a940a051946060727642a142a042704240314321a240) = box21891_1_gram22_run0 :=
  box21891_1_gram22_run0_eq

private def box21891_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram22_run0 0 0 2 4 (-93456754338137) false).map Grid.toRows)
private def box21891_1_gram22_left : Option (Grid 12) := box21891_1_gram22_leftRows.map Grid.ofRows
private theorem box21891_1_gram22_left_eq : splitChild? row21891Orientation.signs box21891_1_gram22_run0 0 0 2 4 (-93456754338137) false = box21891_1_gram22_left := by decide +kernel

private def box21891_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram22_run0 0 0 2 4 (-93456754338137) true).map Grid.toRows)
private def box21891_1_gram22_right : Option (Grid 12) := box21891_1_gram22_rightRows.map Grid.ofRows
private theorem box21891_1_gram22_right_eq : splitChild? row21891Orientation.signs box21891_1_gram22_run0 0 0 2 4 (-93456754338137) true = box21891_1_gram22_right := by decide +kernel

private def box21891_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram22_left.bind (run row21891Orientation.signs 32 0x918681768674716486938493619391838491987198baa8b9a9b6a6747164a76297819871a8216190a960976094609160a640b6a9a9b6a6749163a753a25363726172607297627642a342a1427142a04270424031a3214321a2409240))).map Grid.toRows)
private def box21891_1_gram23_run0 : Option (Grid 12) := box21891_1_gram23_run0Rows.map Grid.ofRows
private theorem box21891_1_gram23_run0_eq : (box21891_1_gram22_left.bind (run row21891Orientation.signs 32 0x918681768674716486938493619391838491987198baa8b9a9b6a6747164a76297819871a8216190a960976094609160a640b6a9a9b6a6749163a753a25363726172607297627642a342a1427142a04270424031a3214321a2409240)) = box21891_1_gram23_run0 := by decide +kernel

private def box21891_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram23_run0.bind (run row21891Orientation.signs 14 0x918681768674716486938493619391838491987198baa8b9a9b6a674))).map Grid.toRows)
private def box21891_1_gram23_run32 : Option (Grid 12) := box21891_1_gram23_run32Rows.map Grid.ofRows
private theorem box21891_1_gram23_run32_eq : (box21891_1_gram23_run0.bind (run row21891Orientation.signs 14 0x918681768674716486938493619391838491987198baa8b9a9b6a674)) = box21891_1_gram23_run32 := by decide +kernel

private theorem box21891_1_gram23_run : box21891_1_gram22_left.bind (run row21891Orientation.signs 46 0x918681768674716486938493619391838491987198baa8b9a9b6a6747164a76297819871a8216190a960976094609160a640b6a9a9b6a6749163a753a25363726172607297627642a342a1427142a04270424031a3214321a2409240) = box21891_1_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x918681768674716486938493619391838491987198baa8b9a9b6a6747164a76297819871a8216190a960976094609160a640b6a9a9b6a6749163a753a25363726172607297627642a342a1427142a04270424031a3214321a2409240 box21891_1_gram23_run0_eq (box21891_1_gram23_run32_eq)

def box21891_1_gram23 : Tree 12 := .close 46 0x918681768674716486938493619391838491987198baa8b9a9b6a6747164a76297819871a8216190a960976094609160a640b6a9a9b6a6749163a753a25363726172607297627642a342a1427142a04270424031a3214321a2409240
private theorem box21891_1_gram23_checked : box21891_1_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram23_run (by decide +kernel)

private def box21891_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram22_right.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a9409240b6a9a9b67164869391439762614281329871a96097609460a6409240916363726172607297627642a342734271426142a04270424051a341542143219240))).map Grid.toRows)
private def box21891_1_gram24_run0 : Option (Grid 12) := box21891_1_gram24_run0Rows.map Grid.ofRows
private theorem box21891_1_gram24_run0_eq : (box21891_1_gram22_right.bind (run row21891Orientation.signs 32 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a9409240b6a9a9b67164869391439762614281329871a96097609460a6409240916363726172607297627642a342734271426142a04270424051a341542143219240)) = box21891_1_gram24_run0 := by decide +kernel

private def box21891_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram24_run0.bind (run row21891Orientation.signs 17 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a940))).map Grid.toRows)
private def box21891_1_gram24_run32 : Option (Grid 12) := box21891_1_gram24_run32Rows.map Grid.ofRows
private theorem box21891_1_gram24_run32_eq : (box21891_1_gram24_run0.bind (run row21891Orientation.signs 17 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a940)) = box21891_1_gram24_run32 := by decide +kernel

private theorem box21891_1_gram24_run : box21891_1_gram22_right.bind (run row21891Orientation.signs 49 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a9409240b6a9a9b67164869391439762614281329871a96097609460a6409240916363726172607297627642a342734271426142a04270424051a341542143219240) = box21891_1_gram24_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a9409240b6a9a9b67164869391439762614281329871a96097609460a6409240916363726172607297627642a342734271426142a04270424051a341542143219240 box21891_1_gram24_run0_eq (box21891_1_gram24_run32_eq)

def box21891_1_gram24 : Tree 12 := .close 49 0xa8b9a9b89871a82198baa8b9a9b6a674a25397628132987153718271a751a860a9409240b6a9a9b67164869391439762614281329871a96097609460a6409240916363726172607297627642a342734271426142a04270424051a341542143219240
private theorem box21891_1_gram24_checked : box21891_1_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram24_run (by decide +kernel)

def box21891_1_gram22 : Tree 12 := .split 14 0xb6a9a9b6b6a9a940a051946060727642a142a042704240314321a240 2 4 (-93456754338137) box21891_1_gram23 box21891_1_gram24
private theorem box21891_1_gram22_checked : box21891_1_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram22_run box21891_1_gram22_left_eq box21891_1_gram22_right_eq box21891_1_gram23_checked box21891_1_gram24_checked

private def box21891_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram21_right.bind (run row21891Orientation.signs 23 0xa9b6b6a981328271a9b681328271a940b6a97164614281329460a9406172607276427142a04270424051a3415421))).map Grid.toRows)
private def box21891_1_gram25_run0 : Option (Grid 12) := box21891_1_gram25_run0Rows.map Grid.ofRows
private theorem box21891_1_gram25_run0_eq : (box21891_1_gram21_right.bind (run row21891Orientation.signs 23 0xa9b6b6a981328271a9b681328271a940b6a97164614281329460a9406172607276427142a04270424051a3415421)) = box21891_1_gram25_run0 := by decide +kernel

private theorem box21891_1_gram25_run : box21891_1_gram21_right.bind (run row21891Orientation.signs 23 0xa9b6b6a981328271a9b681328271a940b6a97164614281329460a9406172607276427142a04270424051a3415421) = box21891_1_gram25_run0 :=
  box21891_1_gram25_run0_eq

private def box21891_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram25_run0 0 0 2 4 (-70949320021424) false).map Grid.toRows)
private def box21891_1_gram25_left : Option (Grid 12) := box21891_1_gram25_leftRows.map Grid.ofRows
private theorem box21891_1_gram25_left_eq : splitChild? row21891Orientation.signs box21891_1_gram25_run0 0 0 2 4 (-70949320021424) false = box21891_1_gram25_left := by decide +kernel

private def box21891_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram25_run0 0 0 2 4 (-70949320021424) true).map Grid.toRows)
private def box21891_1_gram25_right : Option (Grid 12) := box21891_1_gram25_rightRows.map Grid.ofRows
private theorem box21891_1_gram25_right_eq : splitChild? row21891Orientation.signs box21891_1_gram25_run0 0 0 2 4 (-70949320021424) true = box21891_1_gram25_right := by decide +kernel

private def box21891_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram25_left.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860a9409240b6a9a9b6a1549143976254328132857153718271a0519460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321))).map Grid.toRows)
private def box21891_1_gram26_run0 : Option (Grid 12) := box21891_1_gram26_run0Rows.map Grid.ofRows
private theorem box21891_1_gram26_run0_eq : (box21891_1_gram25_left.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860a9409240b6a9a9b6a1549143976254328132857153718271a0519460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321)) = box21891_1_gram26_run0 := by decide +kernel

private def box21891_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram26_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860))).map Grid.toRows)
private def box21891_1_gram26_run32 : Option (Grid 12) := box21891_1_gram26_run32Rows.map Grid.ofRows
private theorem box21891_1_gram26_run32_eq : (box21891_1_gram26_run0.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860)) = box21891_1_gram26_run32 := by decide +kernel

private def box21891_1_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram26_run32.bind (run row21891Orientation.signs 8 0x86a08690a64098baa8b9a9b880a6a086))).map Grid.toRows)
private def box21891_1_gram26_run64 : Option (Grid 12) := box21891_1_gram26_run64Rows.map Grid.ofRows
private theorem box21891_1_gram26_run64_eq : (box21891_1_gram26_run32.bind (run row21891Orientation.signs 8 0x86a08690a64098baa8b9a9b880a6a086)) = box21891_1_gram26_run64 := by decide +kernel

private theorem box21891_1_gram26_run : box21891_1_gram25_left.bind (run row21891Orientation.signs 72 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860a9409240b6a9a9b6a1549143976254328132857153718271a0519460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321) = box21891_1_gram26_run64 :=
  run_from_eq row21891Orientation.signs 32 40 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860a9409240b6a9a9b6a1549143976254328132857153718271a0519460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321 box21891_1_gram26_run0_eq (run_from_eq row21891Orientation.signs 32 8 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860 box21891_1_gram26_run32_eq (box21891_1_gram26_run64_eq))

def box21891_1_gram26 : Tree 12 := .close 72 0x86a08690a64098baa8b9a9b880a6a086869390839871a860a940a64098baa8b9a9b8a08686939083976298718671a85180219460a940924098baa8b9a9b697628132987185718271a851a0514051a860a9409240b6a9a9b6a1549143976254328132857153718271a0519460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321
private theorem box21891_1_gram26_checked : box21891_1_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram26_run (by decide +kernel)

private def box21891_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240b6a9a15491439043976270425432813253718271a05140519460a94092407164a154a05492439043867263726072764273426142a04270425432405154214321))).map Grid.toRows)
private def box21891_1_gram27_run0 : Option (Grid 12) := box21891_1_gram27_run0Rows.map Grid.ofRows
private theorem box21891_1_gram27_run0_eq : (box21891_1_gram25_right.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240b6a9a15491439043976270425432813253718271a05140519460a94092407164a154a05492439043867263726072764273426142a04270425432405154214321)) = box21891_1_gram27_run0 := by decide +kernel

private def box21891_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram27_run0.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240))).map Grid.toRows)
private def box21891_1_gram27_run32 : Option (Grid 12) := box21891_1_gram27_run32Rows.map Grid.ofRows
private theorem box21891_1_gram27_run32_eq : (box21891_1_gram27_run0.bind (run row21891Orientation.signs 32 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240)) = box21891_1_gram27_run32 := by decide +kernel

private def box21891_1_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram27_run32.bind (run row21891Orientation.signs 14 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a0868693))).map Grid.toRows)
private def box21891_1_gram27_run64 : Option (Grid 12) := box21891_1_gram27_run64Rows.map Grid.ofRows
private theorem box21891_1_gram27_run64_eq : (box21891_1_gram27_run32.bind (run row21891Orientation.signs 14 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a0868693)) = box21891_1_gram27_run64 := by decide +kernel

private theorem box21891_1_gram27_run : box21891_1_gram25_right.bind (run row21891Orientation.signs 78 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240b6a9a15491439043976270425432813253718271a05140519460a94092407164a154a05492439043867263726072764273426142a04270425432405154214321) = box21891_1_gram27_run64 :=
  run_from_eq row21891Orientation.signs 32 46 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240b6a9a15491439043976270425432813253718271a05140519460a94092407164a154a05492439043867263726072764273426142a04270425432405154214321 box21891_1_gram27_run0_eq (run_from_eq row21891Orientation.signs 32 14 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240 box21891_1_gram27_run32_eq (box21891_1_gram27_run64_eq))

def box21891_1_gram27 : Tree 12 := .close 78 0xa283a253a382a352a342a281a251a860a640a8b9a9b8a186a086869398718671a94098baa8b9a9b691439043976281329871a8219460a940a240924098baa8b9b6a9a9b691436072976298718271a0514051a8219460a940a2409240b6a9a15491439043976270425432813253718271a05140519460a94092407164a154a05492439043867263726072764273426142a04270425432405154214321
private theorem box21891_1_gram27_checked : box21891_1_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram27_run (by decide +kernel)

def box21891_1_gram25 : Tree 12 := .split 23 0xa9b6b6a981328271a9b681328271a940b6a97164614281329460a9406172607276427142a04270424051a3415421 2 4 (-70949320021424) box21891_1_gram26 box21891_1_gram27
private theorem box21891_1_gram25_checked : box21891_1_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram25_run box21891_1_gram25_left_eq box21891_1_gram25_right_eq box21891_1_gram26_checked box21891_1_gram27_checked

def box21891_1_gram21 : Tree 12 := .split 20 0x753254328271a051823173215321432150213210213032104372a34121303210a142432121303210 2 4 (-82203037179780) box21891_1_gram22 box21891_1_gram25
private theorem box21891_1_gram21_checked : box21891_1_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram21_run box21891_1_gram21_left_eq box21891_1_gram21_right_eq box21891_1_gram22_checked box21891_1_gram25_checked

def box21891_1_gram13 : Tree 12 := .split 2 0x70647642 1 2 (77388515825662) box21891_1_gram14 box21891_1_gram21
private theorem box21891_1_gram13_checked : box21891_1_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram13_run box21891_1_gram13_left_eq box21891_1_gram13_right_eq box21891_1_gram14_checked box21891_1_gram21_checked

private def box21891_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_1_gram28_run0 : Option (Grid 12) := box21891_1_gram28_run0Rows.map Grid.ofRows
private theorem box21891_1_gram28_run0_eq : (box21891_1_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_1_gram28_run0 := by decide +kernel

private theorem box21891_1_gram28_run : box21891_1_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_1_gram28_run0 :=
  box21891_1_gram28_run0_eq

def box21891_1_gram28 : Tree 12 := .close 3 0x764242767642
private theorem box21891_1_gram28_checked : box21891_1_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram28_run (by decide +kernel)

def box21891_1_gram12 : Tree 12 := .split 10 0x8271213032102153213032102153213032102153 2 4 (-59695602863067) box21891_1_gram13 box21891_1_gram28
theorem box21891_1_gram12_checked : box21891_1_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram12_run box21891_1_gram12_left_eq box21891_1_gram12_right_eq box21891_1_gram13_checked box21891_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

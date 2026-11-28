module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram56_left.bind (run row27702Orientation.signs 7 0x849363b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_14_gram57_run0 : Option (Grid 12) := box27702_14_gram57_run0Rows.map Grid.ofRows
private theorem box27702_14_gram57_run0_eq : (box27702_14_gram56_left.bind (run row27702Orientation.signs 7 0x849363b9a3b8a6b598b365b3ba53)) = box27702_14_gram57_run0 := by decide +kernel

private theorem box27702_14_gram57_run : box27702_14_gram56_left.bind (run row27702Orientation.signs 7 0x849363b9a3b8a6b598b365b3ba53) = box27702_14_gram57_run0 :=
  box27702_14_gram57_run0_eq

private def box27702_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram57_run0 0 0 1 11 (87466478403719) false).map Grid.toRows)
private def box27702_14_gram57_left : Option (Grid 12) := box27702_14_gram57_leftRows.map Grid.ofRows
private theorem box27702_14_gram57_left_eq : splitChild? row27702Orientation.signs box27702_14_gram57_run0 0 0 1 11 (87466478403719) false = box27702_14_gram57_left := by decide +kernel

private def box27702_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram57_run0 0 0 1 11 (87466478403719) true).map Grid.toRows)
private def box27702_14_gram57_right : Option (Grid 12) := box27702_14_gram57_rightRows.map Grid.ofRows
private theorem box27702_14_gram57_right_eq : splitChild? row27702Orientation.signs box27702_14_gram57_run0 0 0 1 11 (87466478403719) true = box27702_14_gram57_right := by decide +kernel

private def box27702_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram57_left.bind (run row27702Orientation.signs 2 0x50b1b031))).map Grid.toRows)
private def box27702_14_gram58_run0 : Option (Grid 12) := box27702_14_gram58_run0Rows.map Grid.ofRows
private theorem box27702_14_gram58_run0_eq : (box27702_14_gram57_left.bind (run row27702Orientation.signs 2 0x50b1b031)) = box27702_14_gram58_run0 := by decide +kernel

private theorem box27702_14_gram58_run : box27702_14_gram57_left.bind (run row27702Orientation.signs 2 0x50b1b031) = box27702_14_gram58_run0 :=
  box27702_14_gram58_run0_eq

private def box27702_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram58_run0 0 0 3 11 (-120489637762674) false).map Grid.toRows)
private def box27702_14_gram58_left : Option (Grid 12) := box27702_14_gram58_leftRows.map Grid.ofRows
private theorem box27702_14_gram58_left_eq : splitChild? row27702Orientation.signs box27702_14_gram58_run0 0 0 3 11 (-120489637762674) false = box27702_14_gram58_left := by decide +kernel

private def box27702_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram58_run0 0 0 3 11 (-120489637762674) true).map Grid.toRows)
private def box27702_14_gram58_right : Option (Grid 12) := box27702_14_gram58_rightRows.map Grid.ofRows
private theorem box27702_14_gram58_right_eq : splitChild? row27702Orientation.signs box27702_14_gram58_run0 0 0 3 11 (-120489637762674) true = box27702_14_gram58_right := by decide +kernel

private def box27702_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram58_left.bind (run row27702Orientation.signs 32 0x534152b0321052b665b38193b06254b1b261b49054902160914061b38493908360838091403186b963b9a3b8618498b386b364b391b38493ba5343b150b1b031))).map Grid.toRows)
private def box27702_14_gram59_run0 : Option (Grid 12) := box27702_14_gram59_run0Rows.map Grid.ofRows
private theorem box27702_14_gram59_run0_eq : (box27702_14_gram58_left.bind (run row27702Orientation.signs 32 0x534152b0321052b665b38193b06254b1b261b49054902160914061b38493908360838091403186b963b9a3b8618498b386b364b391b38493ba5343b150b1b031)) = box27702_14_gram59_run0 := by decide +kernel

private theorem box27702_14_gram59_run : box27702_14_gram58_left.bind (run row27702Orientation.signs 32 0x534152b0321052b665b38193b06254b1b261b49054902160914061b38493908360838091403186b963b9a3b8618498b386b364b391b38493ba5343b150b1b031) = box27702_14_gram59_run0 :=
  box27702_14_gram59_run0_eq

private def box27702_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram59_run0 0 0 1 11 (77685125712884) false).map Grid.toRows)
private def box27702_14_gram59_left : Option (Grid 12) := box27702_14_gram59_leftRows.map Grid.ofRows
private theorem box27702_14_gram59_left_eq : splitChild? row27702Orientation.signs box27702_14_gram59_run0 0 0 1 11 (77685125712884) false = box27702_14_gram59_left := by decide +kernel

private def box27702_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram59_run0 0 0 1 11 (77685125712884) true).map Grid.toRows)
private def box27702_14_gram59_right : Option (Grid 12) := box27702_14_gram59_rightRows.map Grid.ofRows
private theorem box27702_14_gram59_right_eq : splitChild? row27702Orientation.signs box27702_14_gram59_run0 0 0 1 11 (77685125712884) true = box27702_14_gram59_right := by decide +kernel

private def box27702_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram59_left.bind (run row27702Orientation.signs 23 0x42a7a263a653534142b032b0b490a4b865b39083b263ba5354b1b2615341b4903250618480b384b154b150b1b031))).map Grid.toRows)
private def box27702_14_gram60_run0 : Option (Grid 12) := box27702_14_gram60_run0Rows.map Grid.ofRows
private theorem box27702_14_gram60_run0_eq : (box27702_14_gram59_left.bind (run row27702Orientation.signs 23 0x42a7a263a653534142b032b0b490a4b865b39083b263ba5354b1b2615341b4903250618480b384b154b150b1b031)) = box27702_14_gram60_run0 := by decide +kernel

private theorem box27702_14_gram60_run : box27702_14_gram59_left.bind (run row27702Orientation.signs 23 0x42a7a263a653534142b032b0b490a4b865b39083b263ba5354b1b2615341b4903250618480b384b154b150b1b031) = box27702_14_gram60_run0 :=
  box27702_14_gram60_run0_eq

def box27702_14_gram60 : Tree 12 := .close 23 0x42a7a263a653534142b032b0b490a4b865b39083b263ba5354b1b2615341b4903250618480b384b154b150b1b031
private theorem box27702_14_gram60_checked : box27702_14_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram60_run (by decide +kernel)

private def box27702_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram59_right.bind (run row27702Orientation.signs 27 0x32a5a27452635341a23165b042b032b021b0b490b26060b9a4b8a1b5b49384939083b06360b254b143b180b150b140b1b041b431b031))).map Grid.toRows)
private def box27702_14_gram61_run0 : Option (Grid 12) := box27702_14_gram61_run0Rows.map Grid.ofRows
private theorem box27702_14_gram61_run0_eq : (box27702_14_gram59_right.bind (run row27702Orientation.signs 27 0x32a5a27452635341a23165b042b032b021b0b490b26060b9a4b8a1b5b49384939083b06360b254b143b180b150b140b1b041b431b031)) = box27702_14_gram61_run0 := by decide +kernel

private theorem box27702_14_gram61_run : box27702_14_gram59_right.bind (run row27702Orientation.signs 27 0x32a5a27452635341a23165b042b032b021b0b490b26060b9a4b8a1b5b49384939083b06360b254b143b180b150b140b1b041b431b031) = box27702_14_gram61_run0 :=
  box27702_14_gram61_run0_eq

def box27702_14_gram61 : Tree 12 := .close 27 0x32a5a27452635341a23165b042b032b021b0b490b26060b9a4b8a1b5b49384939083b06360b254b143b180b150b140b1b041b431b031
private theorem box27702_14_gram61_checked : box27702_14_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram61_run (by decide +kernel)

def box27702_14_gram59 : Tree 12 := .split 32 0x534152b0321052b665b38193b06254b1b261b49054902160914061b38493908360838091403186b963b9a3b8618498b386b364b391b38493ba5343b150b1b031 1 11 (77685125712884) box27702_14_gram60 box27702_14_gram61
private theorem box27702_14_gram59_checked : box27702_14_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram59_run box27702_14_gram59_left_eq box27702_14_gram59_right_eq box27702_14_gram60_checked box27702_14_gram61_checked

private def box27702_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram58_right.bind (run row27702Orientation.signs 12 0x32105490216061b390836083809186b963b9618498b391b3))).map Grid.toRows)
private def box27702_14_gram62_run0 : Option (Grid 12) := box27702_14_gram62_run0Rows.map Grid.ofRows
private theorem box27702_14_gram62_run0_eq : (box27702_14_gram58_right.bind (run row27702Orientation.signs 12 0x32105490216061b390836083809186b963b9618498b391b3)) = box27702_14_gram62_run0 := by decide +kernel

private theorem box27702_14_gram62_run : box27702_14_gram58_right.bind (run row27702Orientation.signs 12 0x32105490216061b390836083809186b963b9618498b391b3) = box27702_14_gram62_run0 :=
  box27702_14_gram62_run0_eq

private def box27702_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram62_run0 0 0 1 11 (77685125712884) false).map Grid.toRows)
private def box27702_14_gram62_left : Option (Grid 12) := box27702_14_gram62_leftRows.map Grid.ofRows
private theorem box27702_14_gram62_left_eq : splitChild? row27702Orientation.signs box27702_14_gram62_run0 0 0 1 11 (77685125712884) false = box27702_14_gram62_left := by decide +kernel

private def box27702_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram62_run0 0 0 1 11 (77685125712884) true).map Grid.toRows)
private def box27702_14_gram62_right : Option (Grid 12) := box27702_14_gram62_rightRows.map Grid.ofRows
private theorem box27702_14_gram62_right_eq : splitChild? row27702Orientation.signs box27702_14_gram62_run0 0 0 1 11 (77685125712884) true = box27702_14_gram62_right := by decide +kernel

private def box27702_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram62_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a253321021b0b2635263a65352b1b261526121b03210a4b861b565b3ba5353b1b261534121b061b565b354b1b261534121b0b4909083b26121b0618464b380b3849384b154b143b1b031))).map Grid.toRows)
private def box27702_14_gram63_run0 : Option (Grid 12) := box27702_14_gram63_run0Rows.map Grid.ofRows
private theorem box27702_14_gram63_run0_eq : (box27702_14_gram62_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a263a253321021b0b2635263a65352b1b261526121b03210a4b861b565b3ba5353b1b261534121b061b565b354b1b261534121b0b4909083b26121b0618464b380b3849384b154b143b1b031)) = box27702_14_gram63_run0 := by decide +kernel

private def box27702_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram63_run0.bind (run row27702Orientation.signs 9 0xb42042a7b263a263a253321021b0b2635263))).map Grid.toRows)
private def box27702_14_gram63_run32 : Option (Grid 12) := box27702_14_gram63_run32Rows.map Grid.ofRows
private theorem box27702_14_gram63_run32_eq : (box27702_14_gram63_run0.bind (run row27702Orientation.signs 9 0xb42042a7b263a263a253321021b0b2635263)) = box27702_14_gram63_run32 := by decide +kernel

private theorem box27702_14_gram63_run : box27702_14_gram62_left.bind (run row27702Orientation.signs 41 0xb42042a7b263a263a253321021b0b2635263a65352b1b261526121b03210a4b861b565b3ba5353b1b261534121b061b565b354b1b261534121b0b4909083b26121b0618464b380b3849384b154b143b1b031) = box27702_14_gram63_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xb42042a7b263a263a253321021b0b2635263a65352b1b261526121b03210a4b861b565b3ba5353b1b261534121b061b565b354b1b261534121b0b4909083b26121b0618464b380b3849384b154b143b1b031 box27702_14_gram63_run0_eq (box27702_14_gram63_run32_eq)

def box27702_14_gram63 : Tree 12 := .close 41 0xb42042a7b263a263a253321021b0b2635263a65352b1b261526121b03210a4b861b565b3ba5353b1b261534121b061b565b354b1b261534121b0b4909083b26121b0618464b380b3849384b154b143b1b031
private theorem box27702_14_gram63_checked : box27702_14_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram63_run (by decide +kernel)

private def box27702_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram62_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6a1b595b365b3b2635263ba5354b1b26152615341b4902160325052b6618465b39083608354b1534152b0b49064b361b380b3849354b143b150b140b1b041b031))).map Grid.toRows)
private def box27702_14_gram64_run0 : Option (Grid 12) := box27702_14_gram64_run0Rows.map Grid.ofRows
private theorem box27702_14_gram64_run0_eq : (box27702_14_gram62_right.bind (run row27702Orientation.signs 32 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6a1b595b365b3b2635263ba5354b1b26152615341b4902160325052b6618465b39083608354b1534152b0b49064b361b380b3849354b143b150b140b1b041b031)) = box27702_14_gram64_run0 := by decide +kernel

private def box27702_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram64_run0.bind (run row27702Orientation.signs 13 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6))).map Grid.toRows)
private def box27702_14_gram64_run32 : Option (Grid 12) := box27702_14_gram64_run32Rows.map Grid.ofRows
private theorem box27702_14_gram64_run32_eq : (box27702_14_gram64_run0.bind (run row27702Orientation.signs 13 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6)) = box27702_14_gram64_run32 := by decide +kernel

private theorem box27702_14_gram64_run : box27702_14_gram62_right.bind (run row27702Orientation.signs 45 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6a1b595b365b3b2635263ba5354b1b26152615341b4902160325052b6618465b39083608354b1534152b0b49064b361b380b3849354b143b150b140b1b041b031) = box27702_14_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6a1b595b365b3b2635263ba5354b1b26152615341b4902160325052b6618465b39083608354b1534152b0b49064b361b380b3849354b143b150b140b1b041b031 box27702_14_gram64_run0_eq (box27702_14_gram64_run32_eq)

def box27702_14_gram64 : Tree 12 := .close 45 0xb062b24042a7a263a653a253a2b1534152903250a4b892b652b6a1b595b365b3b2635263ba5354b1b26152615341b4902160325052b6618465b39083608354b1534152b0b49064b361b380b3849354b143b150b140b1b041b031
private theorem box27702_14_gram64_checked : box27702_14_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram64_run (by decide +kernel)

def box27702_14_gram62 : Tree 12 := .split 12 0x32105490216061b390836083809186b963b9618498b391b3 1 11 (77685125712884) box27702_14_gram63 box27702_14_gram64
private theorem box27702_14_gram62_checked : box27702_14_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram62_run box27702_14_gram62_left_eq box27702_14_gram62_right_eq box27702_14_gram63_checked box27702_14_gram64_checked

def box27702_14_gram58 : Tree 12 := .split 2 0x50b1b031 3 11 (-120489637762674) box27702_14_gram59 box27702_14_gram62
private theorem box27702_14_gram58_checked : box27702_14_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram58_run box27702_14_gram58_left_eq box27702_14_gram58_right_eq box27702_14_gram59_checked box27702_14_gram62_checked

private def box27702_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram57_right.bind (run row27702Orientation.signs 32 0x642060b942a7a25360b26481534154b042b032b0b4905290a4b892b6b29632b49083403195b092b052b042b0b490b26060b981b480b461b3b49384939083804360b243b150b140b1b041b031))).map Grid.toRows)
private def box27702_14_gram65_run0 : Option (Grid 12) := box27702_14_gram65_run0Rows.map Grid.ofRows
private theorem box27702_14_gram65_run0_eq : (box27702_14_gram57_right.bind (run row27702Orientation.signs 32 0x642060b942a7a25360b26481534154b042b032b0b4905290a4b892b6b29632b49083403195b092b052b042b0b490b26060b981b480b461b3b49384939083804360b243b150b140b1b041b031)) = box27702_14_gram65_run0 := by decide +kernel

private def box27702_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram65_run0.bind (run row27702Orientation.signs 6 0x642060b942a7a25360b26481))).map Grid.toRows)
private def box27702_14_gram65_run32 : Option (Grid 12) := box27702_14_gram65_run32Rows.map Grid.ofRows
private theorem box27702_14_gram65_run32_eq : (box27702_14_gram65_run0.bind (run row27702Orientation.signs 6 0x642060b942a7a25360b26481)) = box27702_14_gram65_run32 := by decide +kernel

private theorem box27702_14_gram65_run : box27702_14_gram57_right.bind (run row27702Orientation.signs 38 0x642060b942a7a25360b26481534154b042b032b0b4905290a4b892b6b29632b49083403195b092b052b042b0b490b26060b981b480b461b3b49384939083804360b243b150b140b1b041b031) = box27702_14_gram65_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x642060b942a7a25360b26481534154b042b032b0b4905290a4b892b6b29632b49083403195b092b052b042b0b490b26060b981b480b461b3b49384939083804360b243b150b140b1b041b031 box27702_14_gram65_run0_eq (box27702_14_gram65_run32_eq)

def box27702_14_gram65 : Tree 12 := .close 38 0x642060b942a7a25360b26481534154b042b032b0b4905290a4b892b6b29632b49083403195b092b052b042b0b490b26060b981b480b461b3b49384939083804360b243b150b140b1b041b031
private theorem box27702_14_gram65_checked : box27702_14_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram65_run (by decide +kernel)

def box27702_14_gram57 : Tree 12 := .split 7 0x849363b9a3b8a6b598b365b3ba53 1 11 (87466478403719) box27702_14_gram58 box27702_14_gram65
theorem box27702_14_gram57_checked : box27702_14_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram57_run box27702_14_gram57_left_eq box27702_14_gram57_right_eq box27702_14_gram58_checked box27702_14_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10.Bounds

/-! # Gram checks for row 21997 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21997_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram6_right.bind (run row21997Orientation.signs 16 0x60b2a091b690a197a09790837190718591b381b390b380b3b25353b1b051b031))).map Grid.toRows)
private def box21997_10_gram8_run0 : Option (Grid 12) := box21997_10_gram8_run0Rows.map Grid.ofRows
private theorem box21997_10_gram8_run0_eq : (box21997_10_gram6_right.bind (run row21997Orientation.signs 16 0x60b2a091b690a197a09790837190718591b381b390b380b3b25353b1b051b031)) = box21997_10_gram8_run0 := by decide +kernel

private theorem box21997_10_gram8_run : box21997_10_gram6_right.bind (run row21997Orientation.signs 16 0x60b2a091b690a197a09790837190718591b381b390b380b3b25353b1b051b031) = box21997_10_gram8_run0 :=
  box21997_10_gram8_run0_eq

private def box21997_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram8_run0 0 0 1 11 (125025950713736) false).map Grid.toRows)
private def box21997_10_gram8_left : Option (Grid 12) := box21997_10_gram8_leftRows.map Grid.ofRows
private theorem box21997_10_gram8_left_eq : splitChild? row21997Orientation.signs box21997_10_gram8_run0 0 0 1 11 (125025950713736) false = box21997_10_gram8_left := by decide +kernel

private def box21997_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram8_run0 0 0 1 11 (125025950713736) true).map Grid.toRows)
private def box21997_10_gram8_right : Option (Grid 12) := box21997_10_gram8_rightRows.map Grid.ofRows
private theorem box21997_10_gram8_right_eq : splitChild? row21997Orientation.signs box21997_10_gram8_run0 0 0 1 11 (125025950713736) true = box21997_10_gram8_right := by decide +kernel

private def box21997_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram8_left.bind (run row21997Orientation.signs 32 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b094b0b4a0b69021303210a09792b382b360b254b17091b4a0b6902130a0979083b253321021b57385718585b391b381b380b3b253a3b153b1a0b150b1b051b031))).map Grid.toRows)
private def box21997_10_gram9_run0 : Option (Grid 12) := box21997_10_gram9_run0Rows.map Grid.ofRows
private theorem box21997_10_gram9_run0_eq : (box21997_10_gram8_left.bind (run row21997Orientation.signs 32 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b094b0b4a0b69021303210a09792b382b360b254b17091b4a0b6902130a0979083b253321021b57385718585b391b381b380b3b253a3b153b1a0b150b1b051b031)) = box21997_10_gram9_run0 := by decide +kernel

private def box21997_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram9_run0.bind (run row21997Orientation.signs 12 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b0))).map Grid.toRows)
private def box21997_10_gram9_run32 : Option (Grid 12) := box21997_10_gram9_run32Rows.map Grid.ofRows
private theorem box21997_10_gram9_run32_eq : (box21997_10_gram9_run0.bind (run row21997Orientation.signs 12 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b0)) = box21997_10_gram9_run32 := by decide +kernel

private theorem box21997_10_gram9_run : box21997_10_gram8_left.bind (run row21997Orientation.signs 44 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b094b0b4a0b69021303210a09792b382b360b254b17091b4a0b6902130a0979083b253321021b57385718585b391b381b380b3b253a3b153b1a0b150b1b051b031) = box21997_10_gram9_run32 :=
  run_from_eq row21997Orientation.signs 32 12 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b094b0b4a0b69021303210a09792b382b360b254b17091b4a0b6902130a0979083b253321021b57385718585b391b381b380b3b253a3b153b1a0b150b1b051b031 box21997_10_gram9_run0_eq (box21997_10_gram9_run32_eq)

private def box21997_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram9_run32 0 0 6 7 (130610640181375) false).map Grid.toRows)
private def box21997_10_gram9_left : Option (Grid 12) := box21997_10_gram9_leftRows.map Grid.ofRows
private theorem box21997_10_gram9_left_eq : splitChild? row21997Orientation.signs box21997_10_gram9_run32 0 0 6 7 (130610640181375) false = box21997_10_gram9_left := by decide +kernel

private def box21997_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram9_run32 0 0 6 7 (130610640181375) true).map Grid.toRows)
private def box21997_10_gram9_right : Option (Grid 12) := box21997_10_gram9_rightRows.map Grid.ofRows
private theorem box21997_10_gram9_right_eq : splitChild? row21997Orientation.signs box21997_10_gram9_run32 0 0 6 7 (130610640181375) true = box21997_10_gram9_right := by decide +kernel

private def box21997_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram9_left.bind (run row21997Orientation.signs 4 0x8491658161909460))).map Grid.toRows)
private def box21997_10_gram10_run0 : Option (Grid 12) := box21997_10_gram10_run0Rows.map Grid.ofRows
private theorem box21997_10_gram10_run0_eq : (box21997_10_gram9_left.bind (run row21997Orientation.signs 4 0x8491658161909460)) = box21997_10_gram10_run0 := by decide +kernel

private theorem box21997_10_gram10_run : box21997_10_gram9_left.bind (run row21997Orientation.signs 4 0x8491658161909460) = box21997_10_gram10_run0 :=
  box21997_10_gram10_run0_eq

private def box21997_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram10_run0 0 0 4 7 (-138752335862954) false).map Grid.toRows)
private def box21997_10_gram10_left : Option (Grid 12) := box21997_10_gram10_leftRows.map Grid.ofRows
private theorem box21997_10_gram10_left_eq : splitChild? row21997Orientation.signs box21997_10_gram10_run0 0 0 4 7 (-138752335862954) false = box21997_10_gram10_left := by decide +kernel

private def box21997_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram10_run0 0 0 4 7 (-138752335862954) true).map Grid.toRows)
private def box21997_10_gram10_right : Option (Grid 12) := box21997_10_gram10_rightRows.map Grid.ofRows
private theorem box21997_10_gram10_right_eq : splitChild? row21997Orientation.signs box21997_10_gram10_run0 0 0 4 7 (-138752335862954) true = box21997_10_gram10_right := by decide +kernel

private theorem box21997_10_gram11_run : box21997_10_gram10_left.bind (run row21997Orientation.signs 0 0x0) = box21997_10_gram10_left :=
  run_from_zero row21997Orientation.signs 0 box21997_10_gram10_left

private def box21997_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram10_left 0 0 8 10 (-140019470042730) false).map Grid.toRows)
private def box21997_10_gram11_left : Option (Grid 12) := box21997_10_gram11_leftRows.map Grid.ofRows
private theorem box21997_10_gram11_left_eq : splitChild? row21997Orientation.signs box21997_10_gram10_left 0 0 8 10 (-140019470042730) false = box21997_10_gram11_left := by decide +kernel

private def box21997_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram10_left 0 0 8 10 (-140019470042730) true).map Grid.toRows)
private def box21997_10_gram11_right : Option (Grid 12) := box21997_10_gram11_rightRows.map Grid.ofRows
private theorem box21997_10_gram11_right_eq : splitChild? row21997Orientation.signs box21997_10_gram10_left 0 0 8 10 (-140019470042730) true = box21997_10_gram11_right := by decide +kernel

private theorem box21997_10_gram12_run : box21997_10_gram11_left.bind (run row21997Orientation.signs 0 0x0) = box21997_10_gram11_left :=
  run_from_zero row21997Orientation.signs 0 box21997_10_gram11_left

private def box21997_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram11_left 0 0 5 6 (132089618626242) false).map Grid.toRows)
private def box21997_10_gram12_left : Option (Grid 12) := box21997_10_gram12_leftRows.map Grid.ofRows
private theorem box21997_10_gram12_left_eq : splitChild? row21997Orientation.signs box21997_10_gram11_left 0 0 5 6 (132089618626242) false = box21997_10_gram12_left := by decide +kernel

private def box21997_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram11_left 0 0 5 6 (132089618626242) true).map Grid.toRows)
private def box21997_10_gram12_right : Option (Grid 12) := box21997_10_gram12_rightRows.map Grid.ofRows
private theorem box21997_10_gram12_right_eq : splitChild? row21997Orientation.signs box21997_10_gram11_left 0 0 5 6 (132089618626242) true = box21997_10_gram12_right := by decide +kernel

private def box21997_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram12_left.bind (run row21997Orientation.signs 5 0x76a47052b73273857562))).map Grid.toRows)
private def box21997_10_gram13_run0 : Option (Grid 12) := box21997_10_gram13_run0Rows.map Grid.ofRows
private theorem box21997_10_gram13_run0_eq : (box21997_10_gram12_left.bind (run row21997Orientation.signs 5 0x76a47052b73273857562)) = box21997_10_gram13_run0 := by decide +kernel

private theorem box21997_10_gram13_run : box21997_10_gram12_left.bind (run row21997Orientation.signs 5 0x76a47052b73273857562) = box21997_10_gram13_run0 :=
  box21997_10_gram13_run0_eq

private def box21997_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram13_run0 0 0 4 8 (-15383615463706) false).map Grid.toRows)
private def box21997_10_gram13_left : Option (Grid 12) := box21997_10_gram13_leftRows.map Grid.ofRows
private theorem box21997_10_gram13_left_eq : splitChild? row21997Orientation.signs box21997_10_gram13_run0 0 0 4 8 (-15383615463706) false = box21997_10_gram13_left := by decide +kernel

private def box21997_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram13_run0 0 0 4 8 (-15383615463706) true).map Grid.toRows)
private def box21997_10_gram13_right : Option (Grid 12) := box21997_10_gram13_rightRows.map Grid.ofRows
private theorem box21997_10_gram13_right_eq : splitChild? row21997Orientation.signs box21997_10_gram13_run0 0 0 4 8 (-15383615463706) true = box21997_10_gram13_right := by decide +kernel

private def box21997_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram13_left.bind (run row21997Orientation.signs 27 0x7496947676a4a690946074ba97b894a7a0b4b7a460b2b732b6a0b4a097b873b8a097b7a4a674a0b1403174ba97b843b8a1b4b7a4b481))).map Grid.toRows)
private def box21997_10_gram14_run0 : Option (Grid 12) := box21997_10_gram14_run0Rows.map Grid.ofRows
private theorem box21997_10_gram14_run0_eq : (box21997_10_gram13_left.bind (run row21997Orientation.signs 27 0x7496947676a4a690946074ba97b894a7a0b4b7a460b2b732b6a0b4a097b873b8a097b7a4a674a0b1403174ba97b843b8a1b4b7a4b481)) = box21997_10_gram14_run0 := by decide +kernel

private theorem box21997_10_gram14_run : box21997_10_gram13_left.bind (run row21997Orientation.signs 27 0x7496947676a4a690946074ba97b894a7a0b4b7a460b2b732b6a0b4a097b873b8a097b7a4a674a0b1403174ba97b843b8a1b4b7a4b481) = box21997_10_gram14_run0 :=
  box21997_10_gram14_run0_eq

def box21997_10_gram14 : Tree 12 := .close 27 0x7496947676a4a690946074ba97b894a7a0b4b7a460b2b732b6a0b4a097b873b8a097b7a4a674a0b1403174ba97b843b8a1b4b7a4b481
private theorem box21997_10_gram14_checked : box21997_10_gram14.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box21997_10_gram14_run (by decide +kernel)

private def box21997_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram13_right.bind (run row21997Orientation.signs 6 0x658775867685658486916184))).map Grid.toRows)
private def box21997_10_gram15_run0 : Option (Grid 12) := box21997_10_gram15_run0Rows.map Grid.ofRows
private theorem box21997_10_gram15_run0_eq : (box21997_10_gram13_right.bind (run row21997Orientation.signs 6 0x658775867685658486916184)) = box21997_10_gram15_run0 := by decide +kernel

private theorem box21997_10_gram15_run : box21997_10_gram13_right.bind (run row21997Orientation.signs 6 0x658775867685658486916184) = box21997_10_gram15_run0 :=
  box21997_10_gram15_run0_eq

def box21997_10_gram15 : Tree 12 := .close 6 0x658775867685658486916184
private theorem box21997_10_gram15_checked : box21997_10_gram15.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram15_run (by decide +kernel)

def box21997_10_gram13 : Tree 12 := .split 5 0x76a47052b73273857562 4 8 (-15383615463706) box21997_10_gram14 box21997_10_gram15
private theorem box21997_10_gram13_checked : box21997_10_gram13.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram13_run box21997_10_gram13_left_eq box21997_10_gram13_right_eq box21997_10_gram14_checked box21997_10_gram15_checked

private def box21997_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram12_right.bind (run row21997Orientation.signs 11 0x85767685756265b1b69186917691b690619061b56052))).map Grid.toRows)
private def box21997_10_gram16_run0 : Option (Grid 12) := box21997_10_gram16_run0Rows.map Grid.ofRows
private theorem box21997_10_gram16_run0_eq : (box21997_10_gram12_right.bind (run row21997Orientation.signs 11 0x85767685756265b1b69186917691b690619061b56052)) = box21997_10_gram16_run0 := by decide +kernel

private theorem box21997_10_gram16_run : box21997_10_gram12_right.bind (run row21997Orientation.signs 11 0x85767685756265b1b69186917691b690619061b56052) = box21997_10_gram16_run0 :=
  box21997_10_gram16_run0_eq

def box21997_10_gram16 : Tree 12 := .close 11 0x85767685756265b1b69186917691b690619061b56052
private theorem box21997_10_gram16_checked : box21997_10_gram16.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram16_run (by decide +kernel)

def box21997_10_gram12 : Tree 12 := .split 0 0x0 5 6 (132089618626242) box21997_10_gram13 box21997_10_gram16
private theorem box21997_10_gram12_checked : box21997_10_gram12.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram12_run box21997_10_gram12_left_eq box21997_10_gram12_right_eq box21997_10_gram13_checked box21997_10_gram16_checked

private def box21997_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram11_right.bind (run row21997Orientation.signs 29 0x61a7619771969176a684618486917691a690a9b897b8b7a884a571a461a4a674a8b3b783a34176b8a3b873b8b7a8a398a198a587a875a584a5b3))).map Grid.toRows)
private def box21997_10_gram17_run0 : Option (Grid 12) := box21997_10_gram17_run0Rows.map Grid.ofRows
private theorem box21997_10_gram17_run0_eq : (box21997_10_gram11_right.bind (run row21997Orientation.signs 29 0x61a7619771969176a684618486917691a690a9b897b8b7a884a571a461a4a674a8b3b783a34176b8a3b873b8b7a8a398a198a587a875a584a5b3)) = box21997_10_gram17_run0 := by decide +kernel

private theorem box21997_10_gram17_run : box21997_10_gram11_right.bind (run row21997Orientation.signs 29 0x61a7619771969176a684618486917691a690a9b897b8b7a884a571a461a4a674a8b3b783a34176b8a3b873b8b7a8a398a198a587a875a584a5b3) = box21997_10_gram17_run0 :=
  box21997_10_gram17_run0_eq

def box21997_10_gram17 : Tree 12 := .close 29 0x61a7619771969176a684618486917691a690a9b897b8b7a884a571a461a4a674a8b3b783a34176b8a3b873b8b7a8a398a198a587a875a584a5b3
private theorem box21997_10_gram17_checked : box21997_10_gram17.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram17_run (by decide +kernel)

def box21997_10_gram11 : Tree 12 := .split 0 0x0 8 10 (-140019470042730) box21997_10_gram12 box21997_10_gram17
private theorem box21997_10_gram11_checked : box21997_10_gram11.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram11_run box21997_10_gram11_left_eq box21997_10_gram11_right_eq box21997_10_gram12_checked box21997_10_gram17_checked

private def box21997_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram10_right.bind (run row21997Orientation.signs 6 0x618486916184a84174858475))).map Grid.toRows)
private def box21997_10_gram18_run0 : Option (Grid 12) := box21997_10_gram18_run0Rows.map Grid.ofRows
private theorem box21997_10_gram18_run0_eq : (box21997_10_gram10_right.bind (run row21997Orientation.signs 6 0x618486916184a84174858475)) = box21997_10_gram18_run0 := by decide +kernel

private theorem box21997_10_gram18_run : box21997_10_gram10_right.bind (run row21997Orientation.signs 6 0x618486916184a84174858475) = box21997_10_gram18_run0 :=
  box21997_10_gram18_run0_eq

private def box21997_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram18_run0 0 0 8 10 (-147183356797267) false).map Grid.toRows)
private def box21997_10_gram18_left : Option (Grid 12) := box21997_10_gram18_leftRows.map Grid.ofRows
private theorem box21997_10_gram18_left_eq : splitChild? row21997Orientation.signs box21997_10_gram18_run0 0 0 8 10 (-147183356797267) false = box21997_10_gram18_left := by decide +kernel

private def box21997_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram18_run0 0 0 8 10 (-147183356797267) true).map Grid.toRows)
private def box21997_10_gram18_right : Option (Grid 12) := box21997_10_gram18_rightRows.map Grid.ofRows
private theorem box21997_10_gram18_right_eq : splitChild? row21997Orientation.signs box21997_10_gram18_run0 0 0 8 10 (-147183356797267) true = box21997_10_gram18_right := by decide +kernel

private def box21997_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram18_left.bind (run row21997Orientation.signs 8 0x618486916184a0b38691a3b861848691))).map Grid.toRows)
private def box21997_10_gram19_run0 : Option (Grid 12) := box21997_10_gram19_run0Rows.map Grid.ofRows
private theorem box21997_10_gram19_run0_eq : (box21997_10_gram18_left.bind (run row21997Orientation.signs 8 0x618486916184a0b38691a3b861848691)) = box21997_10_gram19_run0 := by decide +kernel

private theorem box21997_10_gram19_run : box21997_10_gram18_left.bind (run row21997Orientation.signs 8 0x618486916184a0b38691a3b861848691) = box21997_10_gram19_run0 :=
  box21997_10_gram19_run0_eq

private def box21997_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram19_run0 0 0 7 11 (-126928296029739) false).map Grid.toRows)
private def box21997_10_gram19_left : Option (Grid 12) := box21997_10_gram19_leftRows.map Grid.ofRows
private theorem box21997_10_gram19_left_eq : splitChild? row21997Orientation.signs box21997_10_gram19_run0 0 0 7 11 (-126928296029739) false = box21997_10_gram19_left := by decide +kernel

private def box21997_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram19_run0 0 0 7 11 (-126928296029739) true).map Grid.toRows)
private def box21997_10_gram19_right : Option (Grid 12) := box21997_10_gram19_rightRows.map Grid.ofRows
private theorem box21997_10_gram19_right_eq : splitChild? row21997Orientation.signs box21997_10_gram19_run0 0 0 7 11 (-126928296029739) true = box21997_10_gram19_right := by decide +kernel

private def box21997_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram19_left.bind (run row21997Orientation.signs 10 0x907670b3b7a3769397836372703273ba76b873b8))).map Grid.toRows)
private def box21997_10_gram20_run0 : Option (Grid 12) := box21997_10_gram20_run0Rows.map Grid.ofRows
private theorem box21997_10_gram20_run0_eq : (box21997_10_gram19_left.bind (run row21997Orientation.signs 10 0x907670b3b7a3769397836372703273ba76b873b8)) = box21997_10_gram20_run0 := by decide +kernel

private theorem box21997_10_gram20_run : box21997_10_gram19_left.bind (run row21997Orientation.signs 10 0x907670b3b7a3769397836372703273ba76b873b8) = box21997_10_gram20_run0 :=
  box21997_10_gram20_run0_eq

def box21997_10_gram20 : Tree 12 := .close 10 0x907670b3b7a3769397836372703273ba76b873b8
private theorem box21997_10_gram20_checked : box21997_10_gram20.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box21997_10_gram20_run (by decide +kernel)

private def box21997_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram19_right.bind (run row21997Orientation.signs 32 0x719661a49781a6b0b6907190a1976197a097a187719691767194618460728691769184917190619097b89476847571946184708360b2b73254b186917691b671b4a0719070b997b873b8a09771b6618470b38691))).map Grid.toRows)
private def box21997_10_gram21_run0 : Option (Grid 12) := box21997_10_gram21_run0Rows.map Grid.ofRows
private theorem box21997_10_gram21_run0_eq : (box21997_10_gram19_right.bind (run row21997Orientation.signs 32 0x719661a49781a6b0b6907190a1976197a097a187719691767194618460728691769184917190619097b89476847571946184708360b2b73254b186917691b671b4a0719070b997b873b8a09771b6618470b38691)) = box21997_10_gram21_run0 := by decide +kernel

private def box21997_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram21_run0.bind (run row21997Orientation.signs 10 0x719661a49781a6b0b6907190a1976197a097a187))).map Grid.toRows)
private def box21997_10_gram21_run32 : Option (Grid 12) := box21997_10_gram21_run32Rows.map Grid.ofRows
private theorem box21997_10_gram21_run32_eq : (box21997_10_gram21_run0.bind (run row21997Orientation.signs 10 0x719661a49781a6b0b6907190a1976197a097a187)) = box21997_10_gram21_run32 := by decide +kernel

private theorem box21997_10_gram21_run : box21997_10_gram19_right.bind (run row21997Orientation.signs 42 0x719661a49781a6b0b6907190a1976197a097a187719691767194618460728691769184917190619097b89476847571946184708360b2b73254b186917691b671b4a0719070b997b873b8a09771b6618470b38691) = box21997_10_gram21_run32 :=
  run_from_eq row21997Orientation.signs 32 10 0x719661a49781a6b0b6907190a1976197a097a187719691767194618460728691769184917190619097b89476847571946184708360b2b73254b186917691b671b4a0719070b997b873b8a09771b6618470b38691 box21997_10_gram21_run0_eq (box21997_10_gram21_run32_eq)

def box21997_10_gram21 : Tree 12 := .close 42 0x719661a49781a6b0b6907190a1976197a097a187719691767194618460728691769184917190619097b89476847571946184708360b2b73254b186917691b671b4a0719070b997b873b8a09771b6618470b38691
private theorem box21997_10_gram21_checked : box21997_10_gram21.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram21_run (by decide +kernel)

def box21997_10_gram19 : Tree 12 := .split 8 0x618486916184a0b38691a3b861848691 7 11 (-126928296029739) box21997_10_gram20 box21997_10_gram21
private theorem box21997_10_gram19_checked : box21997_10_gram19.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram19_run box21997_10_gram19_left_eq box21997_10_gram19_right_eq box21997_10_gram20_checked box21997_10_gram21_checked

private def box21997_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram18_right.bind (run row21997Orientation.signs 32 0x9261619091602130921032106197219671867194618460b2b69186919481719097b8b7a884a774856184b7837532a8b18691a84173b8b7a8a19884a761848691))).map Grid.toRows)
private def box21997_10_gram22_run0 : Option (Grid 12) := box21997_10_gram22_run0Rows.map Grid.ofRows
private theorem box21997_10_gram22_run0_eq : (box21997_10_gram18_right.bind (run row21997Orientation.signs 32 0x9261619091602130921032106197219671867194618460b2b69186919481719097b8b7a884a774856184b7837532a8b18691a84173b8b7a8a19884a761848691)) = box21997_10_gram22_run0 := by decide +kernel

private theorem box21997_10_gram22_run : box21997_10_gram18_right.bind (run row21997Orientation.signs 32 0x9261619091602130921032106197219671867194618460b2b69186919481719097b8b7a884a774856184b7837532a8b18691a84173b8b7a8a19884a761848691) = box21997_10_gram22_run0 :=
  box21997_10_gram22_run0_eq

def box21997_10_gram22 : Tree 12 := .close 32 0x9261619091602130921032106197219671867194618460b2b69186919481719097b8b7a884a774856184b7837532a8b18691a84173b8b7a8a19884a761848691
private theorem box21997_10_gram22_checked : box21997_10_gram22.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram22_run (by decide +kernel)

def box21997_10_gram18 : Tree 12 := .split 6 0x618486916184a84174858475 8 10 (-147183356797267) box21997_10_gram19 box21997_10_gram22
private theorem box21997_10_gram18_checked : box21997_10_gram18.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram18_run box21997_10_gram18_left_eq box21997_10_gram18_right_eq box21997_10_gram19_checked box21997_10_gram22_checked

def box21997_10_gram10 : Tree 12 := .split 4 0x8491658161909460 4 7 (-138752335862954) box21997_10_gram11 box21997_10_gram18
private theorem box21997_10_gram10_checked : box21997_10_gram10.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram10_run box21997_10_gram10_left_eq box21997_10_gram10_right_eq box21997_10_gram11_checked box21997_10_gram18_checked

private def box21997_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram9_right.bind (run row21997Orientation.signs 6 0xb76284916581b6909460a640))).map Grid.toRows)
private def box21997_10_gram23_run0 : Option (Grid 12) := box21997_10_gram23_run0Rows.map Grid.ofRows
private theorem box21997_10_gram23_run0_eq : (box21997_10_gram9_right.bind (run row21997Orientation.signs 6 0xb76284916581b6909460a640)) = box21997_10_gram23_run0 := by decide +kernel

private theorem box21997_10_gram23_run : box21997_10_gram9_right.bind (run row21997Orientation.signs 6 0xb76284916581b6909460a640) = box21997_10_gram23_run0 :=
  box21997_10_gram23_run0_eq

private def box21997_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram23_run0 0 0 8 10 (-140019470042730) false).map Grid.toRows)
private def box21997_10_gram23_left : Option (Grid 12) := box21997_10_gram23_leftRows.map Grid.ofRows
private theorem box21997_10_gram23_left_eq : splitChild? row21997Orientation.signs box21997_10_gram23_run0 0 0 8 10 (-140019470042730) false = box21997_10_gram23_left := by decide +kernel

private def box21997_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram23_run0 0 0 8 10 (-140019470042730) true).map Grid.toRows)
private def box21997_10_gram23_right : Option (Grid 12) := box21997_10_gram23_rightRows.map Grid.ofRows
private theorem box21997_10_gram23_right_eq : splitChild? row21997Orientation.signs box21997_10_gram23_run0 0 0 8 10 (-140019470042730) true = box21997_10_gram23_right := by decide +kernel

private def box21997_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram23_left.bind (run row21997Orientation.signs 2 0xa0b3a3b8))).map Grid.toRows)
private def box21997_10_gram24_run0 : Option (Grid 12) := box21997_10_gram24_run0Rows.map Grid.ofRows
private theorem box21997_10_gram24_run0_eq : (box21997_10_gram23_left.bind (run row21997Orientation.signs 2 0xa0b3a3b8)) = box21997_10_gram24_run0 := by decide +kernel

private theorem box21997_10_gram24_run : box21997_10_gram23_left.bind (run row21997Orientation.signs 2 0xa0b3a3b8) = box21997_10_gram24_run0 :=
  box21997_10_gram24_run0_eq

private def box21997_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram24_run0 0 0 5 6 (124370499391132) false).map Grid.toRows)
private def box21997_10_gram24_left : Option (Grid 12) := box21997_10_gram24_leftRows.map Grid.ofRows
private theorem box21997_10_gram24_left_eq : splitChild? row21997Orientation.signs box21997_10_gram24_run0 0 0 5 6 (124370499391132) false = box21997_10_gram24_left := by decide +kernel

private def box21997_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram24_run0 0 0 5 6 (124370499391132) true).map Grid.toRows)
private def box21997_10_gram24_right : Option (Grid 12) := box21997_10_gram24_rightRows.map Grid.ofRows
private theorem box21997_10_gram24_right_eq : splitChild? row21997Orientation.signs box21997_10_gram24_run0 0 0 5 6 (124370499391132) true = box21997_10_gram24_right := by decide +kernel

private theorem box21997_10_gram25_run : box21997_10_gram24_left.bind (run row21997Orientation.signs 0 0x0) = box21997_10_gram24_left :=
  run_from_zero row21997Orientation.signs 0 box21997_10_gram24_left

private def box21997_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram24_left 0 0 4 7 (-152328569890505) false).map Grid.toRows)
private def box21997_10_gram25_left : Option (Grid 12) := box21997_10_gram25_leftRows.map Grid.ofRows
private theorem box21997_10_gram25_left_eq : splitChild? row21997Orientation.signs box21997_10_gram24_left 0 0 4 7 (-152328569890505) false = box21997_10_gram25_left := by decide +kernel

private def box21997_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram24_left 0 0 4 7 (-152328569890505) true).map Grid.toRows)
private def box21997_10_gram25_right : Option (Grid 12) := box21997_10_gram25_rightRows.map Grid.ofRows
private theorem box21997_10_gram25_right_eq : splitChild? row21997Orientation.signs box21997_10_gram24_left 0 0 4 7 (-152328569890505) true = box21997_10_gram25_right := by decide +kernel

private def box21997_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram25_left.bind (run row21997Orientation.signs 2 0x61b56584))).map Grid.toRows)
private def box21997_10_gram26_run0 : Option (Grid 12) := box21997_10_gram26_run0Rows.map Grid.ofRows
private theorem box21997_10_gram26_run0_eq : (box21997_10_gram25_left.bind (run row21997Orientation.signs 2 0x61b56584)) = box21997_10_gram26_run0 := by decide +kernel

private theorem box21997_10_gram26_run : box21997_10_gram25_left.bind (run row21997Orientation.signs 2 0x61b56584) = box21997_10_gram26_run0 :=
  box21997_10_gram26_run0_eq

private def box21997_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram26_run0 0 0 0 10 (-8092448735231) false).map Grid.toRows)
private def box21997_10_gram26_left : Option (Grid 12) := box21997_10_gram26_leftRows.map Grid.ofRows
private theorem box21997_10_gram26_left_eq : splitChild? row21997Orientation.signs box21997_10_gram26_run0 0 0 0 10 (-8092448735231) false = box21997_10_gram26_left := by decide +kernel

private def box21997_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram26_run0 0 0 0 10 (-8092448735231) true).map Grid.toRows)
private def box21997_10_gram26_right : Option (Grid 12) := box21997_10_gram26_rightRows.map Grid.ofRows
private theorem box21997_10_gram26_right_eq : splitChild? row21997Orientation.signs box21997_10_gram26_run0 0 0 0 10 (-8092448735231) true = box21997_10_gram26_right := by decide +kernel

private def box21997_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram26_left.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a1646072769197816581a690a19071ba70a9a09761b571a461a4a1646072769197816581a690a19071a970a9a09761b56072869176919781658171a970a971a461a4a164a690a190))).map Grid.toRows)
private def box21997_10_gram27_run0 : Option (Grid 12) := box21997_10_gram27_run0Rows.map Grid.ofRows
private theorem box21997_10_gram27_run0_eq : (box21997_10_gram26_left.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a1646072769197816581a690a19071ba70a9a09761b571a461a4a1646072769197816581a690a19071a970a9a09761b56072869176919781658171a970a971a461a4a164a690a190)) = box21997_10_gram27_run0 := by decide +kernel

private def box21997_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram27_run0.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a164607276919781))).map Grid.toRows)
private def box21997_10_gram27_run32 : Option (Grid 12) := box21997_10_gram27_run32Rows.map Grid.ofRows
private theorem box21997_10_gram27_run32_eq : (box21997_10_gram27_run0.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a164607276919781)) = box21997_10_gram27_run32 := by decide +kernel

private def box21997_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram27_run32.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4))).map Grid.toRows)
private def box21997_10_gram27_run64 : Option (Grid 12) := box21997_10_gram27_run64Rows.map Grid.ofRows
private theorem box21997_10_gram27_run64_eq : (box21997_10_gram27_run32.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4)) = box21997_10_gram27_run64 := by decide +kernel

private def box21997_10_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram27_run64.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781))).map Grid.toRows)
private def box21997_10_gram27_run96 : Option (Grid 12) := box21997_10_gram27_run96Rows.map Grid.ofRows
private theorem box21997_10_gram27_run96_eq : (box21997_10_gram27_run64.bind (run row21997Orientation.signs 32 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781)) = box21997_10_gram27_run96 := by decide +kernel

private def box21997_10_gram27_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram27_run96.bind (run row21997Orientation.signs 18 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b5))).map Grid.toRows)
private def box21997_10_gram27_run128 : Option (Grid 12) := box21997_10_gram27_run128Rows.map Grid.ofRows
private theorem box21997_10_gram27_run128_eq : (box21997_10_gram27_run96.bind (run row21997Orientation.signs 18 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b5)) = box21997_10_gram27_run128 := by decide +kernel

private theorem box21997_10_gram27_run : box21997_10_gram26_left.bind (run row21997Orientation.signs 146 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a1646072769197816581a690a19071ba70a9a09761b571a461a4a1646072769197816581a690a19071a970a9a09761b56072869176919781658171a970a971a461a4a164a690a190) = box21997_10_gram27_run128 :=
  run_from_eq row21997Orientation.signs 32 114 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a1646072769197816581a690a19071ba70a9a09761b571a461a4a1646072769197816581a690a19071a970a9a09761b56072869176919781658171a970a971a461a4a164a690a190 box21997_10_gram27_run0_eq (run_from_eq row21997Orientation.signs 32 82 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a164607276919781 box21997_10_gram27_run32_eq (run_from_eq row21997Orientation.signs 32 50 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4 box21997_10_gram27_run64_eq (run_from_eq row21997Orientation.signs 32 18 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781 box21997_10_gram27_run96_eq (box21997_10_gram27_run128_eq))))

def box21997_10_gram27 : Tree 12 := .close 146 0xb175b7a475a47562a5b165b154b17691b461b641b4a0b690b46074ba71baa197a09761b576a471a461a4a1646072b762769170914091b78197816581b6a0b690a690a960b4609460a64074ba71baa197a09761b571a461a4a1646072b762769140919781b6a0b690a690b4609460a64071ba70a9a197a09761b571a461a4a1646072b76276914091b7819781b6a0b690a6909460a64071ba70a9a197a09761b571a461a4a1646072b762b69176919781b690a69071a970a9a197a09761b571a461a4a164607276919781b690a690a19071a970a9a09761b571a461a4a1646072769197816581a690a19071ba70a9a09761b571a461a4a1646072769197816581a690a19071a970a9a09761b56072869176919781658171a970a971a461a4a164a690a190
private theorem box21997_10_gram27_checked : box21997_10_gram27.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box21997_10_gram27_run (by decide +kernel)

private def box21997_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram26_right.bind (run row21997Orientation.signs 8 0x856484b154b1869161b0b6a0b4a0a640))).map Grid.toRows)
private def box21997_10_gram28_run0 : Option (Grid 12) := box21997_10_gram28_run0Rows.map Grid.ofRows
private theorem box21997_10_gram28_run0_eq : (box21997_10_gram26_right.bind (run row21997Orientation.signs 8 0x856484b154b1869161b0b6a0b4a0a640)) = box21997_10_gram28_run0 := by decide +kernel

private theorem box21997_10_gram28_run : box21997_10_gram26_right.bind (run row21997Orientation.signs 8 0x856484b154b1869161b0b6a0b4a0a640) = box21997_10_gram28_run0 :=
  box21997_10_gram28_run0_eq

def box21997_10_gram28 : Tree 12 := .close 8 0x856484b154b1869161b0b6a0b4a0a640
private theorem box21997_10_gram28_checked : box21997_10_gram28.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram28_run (by decide +kernel)

def box21997_10_gram26 : Tree 12 := .split 2 0x61b56584 0 10 (-8092448735231) box21997_10_gram27 box21997_10_gram28
private theorem box21997_10_gram26_checked : box21997_10_gram26.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram26_run box21997_10_gram26_left_eq box21997_10_gram26_right_eq box21997_10_gram27_checked box21997_10_gram28_checked

private def box21997_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram25_right.bind (run row21997Orientation.signs 15 0x61b56584847554b1b4a0a09770917164746242b1769161b5658461848475))).map Grid.toRows)
private def box21997_10_gram29_run0 : Option (Grid 12) := box21997_10_gram29_run0Rows.map Grid.ofRows
private theorem box21997_10_gram29_run0_eq : (box21997_10_gram25_right.bind (run row21997Orientation.signs 15 0x61b56584847554b1b4a0a09770917164746242b1769161b5658461848475)) = box21997_10_gram29_run0 := by decide +kernel

private theorem box21997_10_gram29_run : box21997_10_gram25_right.bind (run row21997Orientation.signs 15 0x61b56584847554b1b4a0a09770917164746242b1769161b5658461848475) = box21997_10_gram29_run0 :=
  box21997_10_gram29_run0_eq

private def box21997_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram29_run0 0 0 7 11 (-121781813119162) false).map Grid.toRows)
private def box21997_10_gram29_left : Option (Grid 12) := box21997_10_gram29_leftRows.map Grid.ofRows
private theorem box21997_10_gram29_left_eq : splitChild? row21997Orientation.signs box21997_10_gram29_run0 0 0 7 11 (-121781813119162) false = box21997_10_gram29_left := by decide +kernel

private def box21997_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram29_run0 0 0 7 11 (-121781813119162) true).map Grid.toRows)
private def box21997_10_gram29_right : Option (Grid 12) := box21997_10_gram29_rightRows.map Grid.ofRows
private theorem box21997_10_gram29_right_eq : splitChild? row21997Orientation.signs box21997_10_gram29_run0 0 0 7 11 (-121781813119162) true = box21997_10_gram29_right := by decide +kernel

private def box21997_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram29_left.bind (run row21997Orientation.signs 13 0x91a4a164a1b3a6909460a9b8a3b8a8b7b7a36072703276b873b8))).map Grid.toRows)
private def box21997_10_gram30_run0 : Option (Grid 12) := box21997_10_gram30_run0Rows.map Grid.ofRows
private theorem box21997_10_gram30_run0_eq : (box21997_10_gram29_left.bind (run row21997Orientation.signs 13 0x91a4a164a1b3a6909460a9b8a3b8a8b7b7a36072703276b873b8)) = box21997_10_gram30_run0 := by decide +kernel

private theorem box21997_10_gram30_run : box21997_10_gram29_left.bind (run row21997Orientation.signs 13 0x91a4a164a1b3a6909460a9b8a3b8a8b7b7a36072703276b873b8) = box21997_10_gram30_run0 :=
  box21997_10_gram30_run0_eq

def box21997_10_gram30 : Tree 12 := .close 13 0x91a4a164a1b3a6909460a9b8a3b8a8b7b7a36072703276b873b8
private theorem box21997_10_gram30_checked : box21997_10_gram30.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box21997_10_gram30_run (by decide +kernel)

private def box21997_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram29_right.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584a164605254b140b18691a6b0b4a0a197a097847561a46584a16454b1a6b0b4a0719097b8a197a097847571b37083b73254b1b4a0719070b997b873b8a09770b3))).map Grid.toRows)
private def box21997_10_gram31_run0 : Option (Grid 12) := box21997_10_gram31_run0Rows.map Grid.ofRows
private theorem box21997_10_gram31_run0_eq : (box21997_10_gram29_right.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584a164605254b140b18691a6b0b4a0a197a097847561a46584a16454b1a6b0b4a0719097b8a197a097847571b37083b73254b1b4a0719070b997b873b8a09770b3)) = box21997_10_gram31_run0 := by decide +kernel

private def box21997_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram31_run0.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584))).map Grid.toRows)
private def box21997_10_gram31_run32 : Option (Grid 12) := box21997_10_gram31_run32Rows.map Grid.ofRows
private theorem box21997_10_gram31_run32_eq : (box21997_10_gram31_run0.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584)) = box21997_10_gram31_run32 := by decide +kernel

private def box21997_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram31_run32.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091))).map Grid.toRows)
private def box21997_10_gram31_run64 : Option (Grid 12) := box21997_10_gram31_run64Rows.map Grid.ofRows
private theorem box21997_10_gram31_run64_eq : (box21997_10_gram31_run32.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091)) = box21997_10_gram31_run64 := by decide +kernel

private def box21997_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram31_run64.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a4))).map Grid.toRows)
private def box21997_10_gram31_run96 : Option (Grid 12) := box21997_10_gram31_run96Rows.map Grid.ofRows
private theorem box21997_10_gram31_run96_eq : (box21997_10_gram31_run64.bind (run row21997Orientation.signs 32 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a4)) = box21997_10_gram31_run96 := by decide +kernel

private def box21997_10_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram31_run96.bind (run row21997Orientation.signs 14 0xba71b75171baa19771b571a4a194b75375627462764242b1b4519460))).map Grid.toRows)
private def box21997_10_gram31_run128 : Option (Grid 12) := box21997_10_gram31_run128Rows.map Grid.ofRows
private theorem box21997_10_gram31_run128_eq : (box21997_10_gram31_run96.bind (run row21997Orientation.signs 14 0xba71b75171baa19771b571a4a194b75375627462764242b1b4519460)) = box21997_10_gram31_run128 := by decide +kernel

private theorem box21997_10_gram31_run : box21997_10_gram29_right.bind (run row21997Orientation.signs 142 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584a164605254b140b18691a6b0b4a0a197a097847561a46584a16454b1a6b0b4a0719097b8a197a097847571b37083b73254b1b4a0719070b997b873b8a09770b3) = box21997_10_gram31_run128 :=
  run_from_eq row21997Orientation.signs 32 110 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584a164605254b140b18691a6b0b4a0a197a097847561a46584a16454b1a6b0b4a0719097b8a197a097847571b37083b73254b1b4a0719070b997b873b8a09770b3 box21997_10_gram31_run0_eq (run_from_eq row21997Orientation.signs 32 78 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584 box21997_10_gram31_run32_eq (run_from_eq row21997Orientation.signs 32 46 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091 box21997_10_gram31_run64_eq (run_from_eq row21997Orientation.signs 32 14 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a4 box21997_10_gram31_run96_eq (box21997_10_gram31_run128_eq))))

def box21997_10_gram31 : Tree 12 := .close 142 0xba71b75171baa19771b571a4a194b75375627462764242b1b451946097b8a1974296548671b573858475846571a46584a164b7537562605254b18691769184914091a6b0b4a0b6907190b460946097b894a761b57385847571a461a46584a164b75375627462605254b142b1a0b18691769184914091a6b0b4a0b690b4609460b64061b5847561a46584a1647562605254b1a0b18691769184914091a6b0b690b4609460b64061b5847561a46584a164605254b186918491a6b0b690b4609460b64061b561a46584a164605286918491a6b0b6909460847561a46584a164605254b140b18691a6b0b4a0a197a097847561a46584a16454b1a6b0b4a0719097b8a197a097847571b37083b73254b1b4a0719070b997b873b8a09770b3
private theorem box21997_10_gram31_checked : box21997_10_gram31.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram31_run (by decide +kernel)

def box21997_10_gram29 : Tree 12 := .split 15 0x61b56584847554b1b4a0a09770917164746242b1769161b5658461848475 7 11 (-121781813119162) box21997_10_gram30 box21997_10_gram31
private theorem box21997_10_gram29_checked : box21997_10_gram29.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram29_run box21997_10_gram29_left_eq box21997_10_gram29_right_eq box21997_10_gram30_checked box21997_10_gram31_checked

def box21997_10_gram25 : Tree 12 := .split 0 0x0 4 7 (-152328569890505) box21997_10_gram26 box21997_10_gram29
private theorem box21997_10_gram25_checked : box21997_10_gram25.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram25_run box21997_10_gram25_left_eq box21997_10_gram25_right_eq box21997_10_gram26_checked box21997_10_gram29_checked

private def box21997_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram24_right.bind (run row21997Orientation.signs 30 0xa194a16494b1b491a6b0b4a094609160a1b561b5a064605265b14091a6b0b6906190b4609460a5877562605265b1b6917691619061b5718575626052))).map Grid.toRows)
private def box21997_10_gram32_run0 : Option (Grid 12) := box21997_10_gram32_run0Rows.map Grid.ofRows
private theorem box21997_10_gram32_run0_eq : (box21997_10_gram24_right.bind (run row21997Orientation.signs 30 0xa194a16494b1b491a6b0b4a094609160a1b561b5a064605265b14091a6b0b6906190b4609460a5877562605265b1b6917691619061b5718575626052)) = box21997_10_gram32_run0 := by decide +kernel

private theorem box21997_10_gram32_run : box21997_10_gram24_right.bind (run row21997Orientation.signs 30 0xa194a16494b1b491a6b0b4a094609160a1b561b5a064605265b14091a6b0b6906190b4609460a5877562605265b1b6917691619061b5718575626052) = box21997_10_gram32_run0 :=
  box21997_10_gram32_run0_eq

def box21997_10_gram32 : Tree 12 := .close 30 0xa194a16494b1b491a6b0b4a094609160a1b561b5a064605265b14091a6b0b6906190b4609460a5877562605265b1b6917691619061b5718575626052
private theorem box21997_10_gram32_checked : box21997_10_gram32.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram32_run (by decide +kernel)

def box21997_10_gram24 : Tree 12 := .split 2 0xa0b3a3b8 5 6 (124370499391132) box21997_10_gram25 box21997_10_gram32
private theorem box21997_10_gram24_checked : box21997_10_gram24.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram24_run box21997_10_gram24_left_eq box21997_10_gram24_right_eq box21997_10_gram25_checked box21997_10_gram32_checked

private def box21997_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram23_right.bind (run row21997Orientation.signs 32 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460946021303210a9b8219684a56184a8b3a5b3a2b3a0b3607270328691948176b8a3b873b8b7a884a561a4a8b3a5b3a341a3b8a398a198a587a287a875a584a5b3))).map Grid.toRows)
private def box21997_10_gram33_run0 : Option (Grid 12) := box21997_10_gram33_run0Rows.map Grid.ofRows
private theorem box21997_10_gram33_run0_eq : (box21997_10_gram23_right.bind (run row21997Orientation.signs 32 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460946021303210a9b8219684a56184a8b3a5b3a2b3a0b3607270328691948176b8a3b873b8b7a884a561a4a8b3a5b3a341a3b8a398a198a587a287a875a584a5b3)) = box21997_10_gram33_run0 := by decide +kernel

private def box21997_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram33_run0.bind (run row21997Orientation.signs 16 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460))).map Grid.toRows)
private def box21997_10_gram33_run32 : Option (Grid 12) := box21997_10_gram33_run32Rows.map Grid.ofRows
private theorem box21997_10_gram33_run32_eq : (box21997_10_gram33_run0.bind (run row21997Orientation.signs 16 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460)) = box21997_10_gram33_run32 := by decide +kernel

private theorem box21997_10_gram33_run : box21997_10_gram23_right.bind (run row21997Orientation.signs 48 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460946021303210a9b8219684a56184a8b3a5b3a2b3a0b3607270328691948176b8a3b873b8b7a884a561a4a8b3a5b3a341a3b8a398a198a587a287a875a584a5b3) = box21997_10_gram33_run32 :=
  run_from_eq row21997Orientation.signs 32 16 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460946021303210a9b8219684a56184a8b3a5b3a2b3a0b3607270328691948176b8a3b873b8b7a884a561a4a8b3a5b3a341a3b8a398a198a587a287a875a584a5b3 box21997_10_gram33_run0_eq (box21997_10_gram33_run32_eq)

def box21997_10_gram33 : Tree 12 := .close 48 0x42a9a9b892a6a2964296a684a85492b3b25354b142b186918491a6b0b4a0b460946021303210a9b8219684a56184a8b3a5b3a2b3a0b3607270328691948176b8a3b873b8b7a884a561a4a8b3a5b3a341a3b8a398a198a587a287a875a584a5b3
private theorem box21997_10_gram33_checked : box21997_10_gram33.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram33_run (by decide +kernel)

def box21997_10_gram23 : Tree 12 := .split 6 0xb76284916581b6909460a640 8 10 (-140019470042730) box21997_10_gram24 box21997_10_gram33
private theorem box21997_10_gram23_checked : box21997_10_gram23.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram23_run box21997_10_gram23_left_eq box21997_10_gram23_right_eq box21997_10_gram24_checked box21997_10_gram33_checked

def box21997_10_gram9 : Tree 12 := .split 44 0x60b2b69060b2b690b25360b2b73284b154b1a8914351a6b094b0b4a0b69021303210a09792b382b360b254b17091b4a0b6902130a0979083b253321021b57385718585b391b381b380b3b253a3b153b1a0b150b1b051b031 6 7 (130610640181375) box21997_10_gram10 box21997_10_gram23
private theorem box21997_10_gram9_checked : box21997_10_gram9.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box21997_10_gram9_run box21997_10_gram9_left_eq box21997_10_gram9_right_eq box21997_10_gram10_checked box21997_10_gram23_checked

private def box21997_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram8_right.bind (run row21997Orientation.signs 32 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690a1907190619094603210a0979083b25360b270914091978132b021b0b690946021b5b7857385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690))).map Grid.toRows)
private def box21997_10_gram34_run0 : Option (Grid 12) := box21997_10_gram34_run0Rows.map Grid.ofRows
private theorem box21997_10_gram34_run0_eq : (box21997_10_gram8_right.bind (run row21997Orientation.signs 32 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690a1907190619094603210a0979083b25360b270914091978132b021b0b690946021b5b7857385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690)) = box21997_10_gram34_run0 := by decide +kernel

private def box21997_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram34_run0.bind (run row21997Orientation.signs 32 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690))).map Grid.toRows)
private def box21997_10_gram34_run32 : Option (Grid 12) := box21997_10_gram34_run32Rows.map Grid.ofRows
private theorem box21997_10_gram34_run32_eq : (box21997_10_gram34_run0.bind (run row21997Orientation.signs 32 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690)) = box21997_10_gram34_run32 := by decide +kernel

private def box21997_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram34_run32.bind (run row21997Orientation.signs 16 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a9))).map Grid.toRows)
private def box21997_10_gram34_run64 : Option (Grid 12) := box21997_10_gram34_run64Rows.map Grid.ofRows
private theorem box21997_10_gram34_run64_eq : (box21997_10_gram34_run32.bind (run row21997Orientation.signs 16 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a9)) = box21997_10_gram34_run64 := by decide +kernel

private theorem box21997_10_gram34_run : box21997_10_gram8_right.bind (run row21997Orientation.signs 80 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690a1907190619094603210a0979083b25360b270914091978132b021b0b690946021b5b7857385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690) = box21997_10_gram34_run64 :=
  run_from_eq row21997Orientation.signs 32 48 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690a1907190619094603210a0979083b25360b270914091978132b021b0b690946021b5b7857385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690 box21997_10_gram34_run0_eq (run_from_eq row21997Orientation.signs 32 16 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690 box21997_10_gram34_run32_eq (box21997_10_gram34_run64_eq))

def box21997_10_gram34 : Tree 12 := .close 80 0x765275b165b1b7a17691b7819781b6a0b690a690a19071906190a960a64071a970a9a09761a4a194a09460b240919781a941a6b094b0b6a0b4a0b690a1907190a9609460a64071ba70a9a097a164a06460b2b73240b140919781a6b0b4a0b690a1907190619094603210a0979083b25360b270914091978132b021b0b690946021b5b7857385718585b391b381b390b380b3b25360b253b1a0b1b051b031b690
private theorem box21997_10_gram34_checked : box21997_10_gram34.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box21997_10_gram34_run (by decide +kernel)

def box21997_10_gram8 : Tree 12 := .split 16 0x60b2a091b690a197a09790837190718591b381b390b380b3b25353b1b051b031 1 11 (125025950713736) box21997_10_gram9 box21997_10_gram34
theorem box21997_10_gram8_checked : box21997_10_gram8.checkToFrom row21997Orientation.signs (fun _ => false) box21997_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box21997_10_gram8_run box21997_10_gram8_left_eq box21997_10_gram8_right_eq box21997_10_gram9_checked box21997_10_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10.Bounds

/-! # Gram checks for row 12077 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_10_gram57_run : box12077_10_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram19_right

private def box12077_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram19_right 0 0 8 10 (-69685450903132) false).map Grid.toRows)
private def box12077_10_gram57_left : Option (Grid 12) := box12077_10_gram57_leftRows.map Grid.ofRows
private theorem box12077_10_gram57_left_eq : splitChild? row12077Orientation.signs box12077_10_gram19_right 0 0 8 10 (-69685450903132) false = box12077_10_gram57_left := by decide +kernel

private def box12077_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram19_right 0 0 8 10 (-69685450903132) true).map Grid.toRows)
private def box12077_10_gram57_right : Option (Grid 12) := box12077_10_gram57_rightRows.map Grid.ofRows
private theorem box12077_10_gram57_right_eq : splitChild? row12077Orientation.signs box12077_10_gram19_right 0 0 8 10 (-69685450903132) true = box12077_10_gram57_right := by decide +kernel

private def box12077_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285))).map Grid.toRows)
private def box12077_10_gram58_run0 : Option (Grid 12) := box12077_10_gram58_run0Rows.map Grid.ofRows
private theorem box12077_10_gram58_run0_eq : (box12077_10_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285)) = box12077_10_gram58_run0 := by decide +kernel

private theorem box12077_10_gram58_run : box12077_10_gram57_left.bind (run row12077Orientation.signs 4 0xa6b9a9b8a685a285) = box12077_10_gram58_run0 :=
  box12077_10_gram58_run0_eq

private def box12077_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram58_run0 0 0 10 11 (-139059443395828) false).map Grid.toRows)
private def box12077_10_gram58_left : Option (Grid 12) := box12077_10_gram58_leftRows.map Grid.ofRows
private theorem box12077_10_gram58_left_eq : splitChild? row12077Orientation.signs box12077_10_gram58_run0 0 0 10 11 (-139059443395828) false = box12077_10_gram58_left := by decide +kernel

private def box12077_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram58_run0 0 0 10 11 (-139059443395828) true).map Grid.toRows)
private def box12077_10_gram58_right : Option (Grid 12) := box12077_10_gram58_rightRows.map Grid.ofRows
private theorem box12077_10_gram58_right_eq : splitChild? row12077Orientation.signs box12077_10_gram58_run0 0 0 10 11 (-139059443395828) true = box12077_10_gram58_right := by decide +kernel

private theorem box12077_10_gram59_run : box12077_10_gram58_left.bind (run row12077Orientation.signs 0 0x0) = box12077_10_gram58_left :=
  run_from_zero row12077Orientation.signs 0 box12077_10_gram58_left

private def box12077_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram58_left 0 0 8 10 (-92325316922573) false).map Grid.toRows)
private def box12077_10_gram59_left : Option (Grid 12) := box12077_10_gram59_leftRows.map Grid.ofRows
private theorem box12077_10_gram59_left_eq : splitChild? row12077Orientation.signs box12077_10_gram58_left 0 0 8 10 (-92325316922573) false = box12077_10_gram59_left := by decide +kernel

private def box12077_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram58_left 0 0 8 10 (-92325316922573) true).map Grid.toRows)
private def box12077_10_gram59_right : Option (Grid 12) := box12077_10_gram59_rightRows.map Grid.ofRows
private theorem box12077_10_gram59_right_eq : splitChild? row12077Orientation.signs box12077_10_gram58_left 0 0 8 10 (-92325316922573) true = box12077_10_gram59_right := by decide +kernel

private def box12077_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram59_left.bind (run row12077Orientation.signs 32 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a194719491722130321097ba87ba74bab4a972a9a9b8a2b8b5a8219792b682b6b286a8b5b29582957295ba8572a995b8b5a892b6b586b28697ba65a8658282a6a9b8a6b8a285))).map Grid.toRows)
private def box12077_10_gram60_run0 : Option (Grid 12) := box12077_10_gram60_run0Rows.map Grid.ofRows
private theorem box12077_10_gram60_run0_eq : (box12077_10_gram59_left.bind (run row12077Orientation.signs 32 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a194719491722130321097ba87ba74bab4a972a9a9b8a2b8b5a8219792b682b6b286a8b5b29582957295ba8572a995b8b5a892b6b586b28697ba65a8658282a6a9b8a6b8a285)) = box12077_10_gram60_run0 := by decide +kernel

private def box12077_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram60_run0.bind (run row12077Orientation.signs 12 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a19471949172))).map Grid.toRows)
private def box12077_10_gram60_run32 : Option (Grid 12) := box12077_10_gram60_run32Rows.map Grid.ofRows
private theorem box12077_10_gram60_run32_eq : (box12077_10_gram60_run0.bind (run row12077Orientation.signs 12 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a19471949172)) = box12077_10_gram60_run32 := by decide +kernel

private theorem box12077_10_gram60_run : box12077_10_gram59_left.bind (run row12077Orientation.signs 44 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a194719491722130321097ba87ba74bab4a972a9a9b8a2b8b5a8219792b682b6b286a8b5b29582957295ba8572a995b8b5a892b6b586b28697ba65a8658282a6a9b8a6b8a285) = box12077_10_gram60_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a194719491722130321097ba87ba74bab4a972a9a9b8a2b8b5a8219792b682b6b286a8b5b29582957295ba8572a995b8b5a892b6b586b28697ba65a8658282a6a9b8a6b8a285 box12077_10_gram60_run0_eq (box12077_10_gram60_run32_eq)

def box12077_10_gram60 : Tree 12 := .close 44 0xa1b9a9b891b8b1a791a781a7a8b5ba85b194a194719491722130321097ba87ba74bab4a972a9a9b8a2b8b5a8219792b682b6b286a8b5b29582957295ba8572a995b8b5a892b6b586b28697ba65a8658282a6a9b8a6b8a285
private theorem box12077_10_gram60_checked : box12077_10_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram60_run (by decide +kernel)

private def box12077_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram59_right.bind (run row12077Orientation.signs 20 0x72a8a28592b682b6b286b2958295b58695b865b8b5a8b5a7658275a874a682a697ba87baa9b8a6b8))).map Grid.toRows)
private def box12077_10_gram61_run0 : Option (Grid 12) := box12077_10_gram61_run0Rows.map Grid.ofRows
private theorem box12077_10_gram61_run0_eq : (box12077_10_gram59_right.bind (run row12077Orientation.signs 20 0x72a8a28592b682b6b286b2958295b58695b865b8b5a8b5a7658275a874a682a697ba87baa9b8a6b8)) = box12077_10_gram61_run0 := by decide +kernel

private theorem box12077_10_gram61_run : box12077_10_gram59_right.bind (run row12077Orientation.signs 20 0x72a8a28592b682b6b286b2958295b58695b865b8b5a8b5a7658275a874a682a697ba87baa9b8a6b8) = box12077_10_gram61_run0 :=
  box12077_10_gram61_run0_eq

private def box12077_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram61_run0 0 0 10 11 (-150524815848986) false).map Grid.toRows)
private def box12077_10_gram61_left : Option (Grid 12) := box12077_10_gram61_leftRows.map Grid.ofRows
private theorem box12077_10_gram61_left_eq : splitChild? row12077Orientation.signs box12077_10_gram61_run0 0 0 10 11 (-150524815848986) false = box12077_10_gram61_left := by decide +kernel

private def box12077_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram61_run0 0 0 10 11 (-150524815848986) true).map Grid.toRows)
private def box12077_10_gram61_right : Option (Grid 12) := box12077_10_gram61_rightRows.map Grid.ofRows
private theorem box12077_10_gram61_right_eq : splitChild? row12077Orientation.signs box12077_10_gram61_run0 0 0 10 11 (-150524815848986) true = box12077_10_gram61_right := by decide +kernel

private def box12077_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram61_left.bind (run row12077Orientation.signs 10 0x974191a7a1947194917297ba74bab4a972a9a9b8))).map Grid.toRows)
private def box12077_10_gram62_run0 : Option (Grid 12) := box12077_10_gram62_run0Rows.map Grid.ofRows
private theorem box12077_10_gram62_run0_eq : (box12077_10_gram61_left.bind (run row12077Orientation.signs 10 0x974191a7a1947194917297ba74bab4a972a9a9b8)) = box12077_10_gram62_run0 := by decide +kernel

private theorem box12077_10_gram62_run : box12077_10_gram61_left.bind (run row12077Orientation.signs 10 0x974191a7a1947194917297ba74bab4a972a9a9b8) = box12077_10_gram62_run0 :=
  box12077_10_gram62_run0_eq

def box12077_10_gram62 : Tree 12 := .close 10 0x974191a7a1947194917297ba74bab4a972a9a9b8
private theorem box12077_10_gram62_checked : box12077_10_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram62_run (by decide +kernel)

private def box12077_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram61_right.bind (run row12077Orientation.signs 15 0xb1a8b1a7a8b5b194a1947194917297ba74bab4a972a9a9b8a2b8b5a8a8b5))).map Grid.toRows)
private def box12077_10_gram63_run0 : Option (Grid 12) := box12077_10_gram63_run0Rows.map Grid.ofRows
private theorem box12077_10_gram63_run0_eq : (box12077_10_gram61_right.bind (run row12077Orientation.signs 15 0xb1a8b1a7a8b5b194a1947194917297ba74bab4a972a9a9b8a2b8b5a8a8b5)) = box12077_10_gram63_run0 := by decide +kernel

private theorem box12077_10_gram63_run : box12077_10_gram61_right.bind (run row12077Orientation.signs 15 0xb1a8b1a7a8b5b194a1947194917297ba74bab4a972a9a9b8a2b8b5a8a8b5) = box12077_10_gram63_run0 :=
  box12077_10_gram63_run0_eq

def box12077_10_gram63 : Tree 12 := .close 15 0xb1a8b1a7a8b5b194a1947194917297ba74bab4a972a9a9b8a2b8b5a8a8b5
private theorem box12077_10_gram63_checked : box12077_10_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram63_run (by decide +kernel)

def box12077_10_gram61 : Tree 12 := .split 20 0x72a8a28592b682b6b286b2958295b58695b865b8b5a8b5a7658275a874a682a697ba87baa9b8a6b8 10 11 (-150524815848986) box12077_10_gram62 box12077_10_gram63
private theorem box12077_10_gram61_checked : box12077_10_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram61_run box12077_10_gram61_left_eq box12077_10_gram61_right_eq box12077_10_gram62_checked box12077_10_gram63_checked

def box12077_10_gram59 : Tree 12 := .split 0 0x0 8 10 (-92325316922573) box12077_10_gram60 box12077_10_gram61
private theorem box12077_10_gram59_checked : box12077_10_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram59_run box12077_10_gram59_left_eq box12077_10_gram59_right_eq box12077_10_gram60_checked box12077_10_gram61_checked

private def box12077_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram58_right.bind (run row12077Orientation.signs 32 0xba85a865a6b865b8b5a8b5a7a8b6ba86a68575a8a8b6a685658287baa8b682a6a6856582a6b8a8b682a6a6856582a6b8a8b682a6a685658282a6a685658282a6a685658282a682a5a286a6b8))).map Grid.toRows)
private def box12077_10_gram64_run0 : Option (Grid 12) := box12077_10_gram64_run0Rows.map Grid.ofRows
private theorem box12077_10_gram64_run0_eq : (box12077_10_gram58_right.bind (run row12077Orientation.signs 32 0xba85a865a6b865b8b5a8b5a7a8b6ba86a68575a8a8b6a685658287baa8b682a6a6856582a6b8a8b682a6a6856582a6b8a8b682a6a685658282a6a685658282a6a685658282a682a5a286a6b8)) = box12077_10_gram64_run0 := by decide +kernel

private def box12077_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram64_run0.bind (run row12077Orientation.signs 6 0xba85a865a6b865b8b5a8b5a7))).map Grid.toRows)
private def box12077_10_gram64_run32 : Option (Grid 12) := box12077_10_gram64_run32Rows.map Grid.ofRows
private theorem box12077_10_gram64_run32_eq : (box12077_10_gram64_run0.bind (run row12077Orientation.signs 6 0xba85a865a6b865b8b5a8b5a7)) = box12077_10_gram64_run32 := by decide +kernel

private theorem box12077_10_gram64_run : box12077_10_gram58_right.bind (run row12077Orientation.signs 38 0xba85a865a6b865b8b5a8b5a7a8b6ba86a68575a8a8b6a685658287baa8b682a6a6856582a6b8a8b682a6a6856582a6b8a8b682a6a685658282a6a685658282a6a685658282a682a5a286a6b8) = box12077_10_gram64_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xba85a865a6b865b8b5a8b5a7a8b6ba86a68575a8a8b6a685658287baa8b682a6a6856582a6b8a8b682a6a6856582a6b8a8b682a6a685658282a6a685658282a6a685658282a682a5a286a6b8 box12077_10_gram64_run0_eq (box12077_10_gram64_run32_eq)

def box12077_10_gram64 : Tree 12 := .close 38 0xba85a865a6b865b8b5a8b5a7a8b6ba86a68575a8a8b6a685658287baa8b682a6a6856582a6b8a8b682a6a6856582a6b8a8b682a6a685658282a6a685658282a6a685658282a682a5a286a6b8
private theorem box12077_10_gram64_checked : box12077_10_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram64_run (by decide +kernel)

def box12077_10_gram58 : Tree 12 := .split 4 0xa6b9a9b8a685a285 10 11 (-139059443395828) box12077_10_gram59 box12077_10_gram64
private theorem box12077_10_gram58_checked : box12077_10_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram58_run box12077_10_gram58_left_eq box12077_10_gram58_right_eq box12077_10_gram59_checked box12077_10_gram64_checked

private def box12077_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_10_gram65_run0 : Option (Grid 12) := box12077_10_gram65_run0Rows.map Grid.ofRows
private theorem box12077_10_gram65_run0_eq : (box12077_10_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_10_gram65_run0 := by decide +kernel

private theorem box12077_10_gram65_run : box12077_10_gram57_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_10_gram65_run0 :=
  box12077_10_gram65_run0_eq

private def box12077_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram65_run0 0 0 10 11 (-139059443395828) false).map Grid.toRows)
private def box12077_10_gram65_left : Option (Grid 12) := box12077_10_gram65_leftRows.map Grid.ofRows
private theorem box12077_10_gram65_left_eq : splitChild? row12077Orientation.signs box12077_10_gram65_run0 0 0 10 11 (-139059443395828) false = box12077_10_gram65_left := by decide +kernel

private def box12077_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram65_run0 0 0 10 11 (-139059443395828) true).map Grid.toRows)
private def box12077_10_gram65_right : Option (Grid 12) := box12077_10_gram65_rightRows.map Grid.ofRows
private theorem box12077_10_gram65_right_eq : splitChild? row12077Orientation.signs box12077_10_gram65_run0 0 0 10 11 (-139059443395828) true = box12077_10_gram65_right := by decide +kernel

private def box12077_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram65_left.bind (run row12077Orientation.signs 2 0x87baa6b8))).map Grid.toRows)
private def box12077_10_gram66_run0 : Option (Grid 12) := box12077_10_gram66_run0Rows.map Grid.ofRows
private theorem box12077_10_gram66_run0_eq : (box12077_10_gram65_left.bind (run row12077Orientation.signs 2 0x87baa6b8)) = box12077_10_gram66_run0 := by decide +kernel

private theorem box12077_10_gram66_run : box12077_10_gram65_left.bind (run row12077Orientation.signs 2 0x87baa6b8) = box12077_10_gram66_run0 :=
  box12077_10_gram66_run0_eq

private def box12077_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram66_run0 0 0 8 10 (-47045584883691) false).map Grid.toRows)
private def box12077_10_gram66_left : Option (Grid 12) := box12077_10_gram66_leftRows.map Grid.ofRows
private theorem box12077_10_gram66_left_eq : splitChild? row12077Orientation.signs box12077_10_gram66_run0 0 0 8 10 (-47045584883691) false = box12077_10_gram66_left := by decide +kernel

private def box12077_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram66_run0 0 0 8 10 (-47045584883691) true).map Grid.toRows)
private def box12077_10_gram66_right : Option (Grid 12) := box12077_10_gram66_rightRows.map Grid.ofRows
private theorem box12077_10_gram66_right_eq : splitChild? row12077Orientation.signs box12077_10_gram66_run0 0 0 8 10 (-47045584883691) true = box12077_10_gram66_right := by decide +kernel

private def box12077_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram66_left.bind (run row12077Orientation.signs 27 0x219691a461a4a1949164a1838163a3b761746130b3a863a860a8a3b7a08374ba76a8b3a8a38787a6b4a6a37687bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_10_gram67_run0 : Option (Grid 12) := box12077_10_gram67_run0Rows.map Grid.ofRows
private theorem box12077_10_gram67_run0_eq : (box12077_10_gram66_left.bind (run row12077Orientation.signs 27 0x219691a461a4a1949164a1838163a3b761746130b3a863a860a8a3b7a08374ba76a8b3a8a38787a6b4a6a37687bab4a9a9b8a6b876a8)) = box12077_10_gram67_run0 := by decide +kernel

private theorem box12077_10_gram67_run : box12077_10_gram66_left.bind (run row12077Orientation.signs 27 0x219691a461a4a1949164a1838163a3b761746130b3a863a860a8a3b7a08374ba76a8b3a8a38787a6b4a6a37687bab4a9a9b8a6b876a8) = box12077_10_gram67_run0 :=
  box12077_10_gram67_run0_eq

def box12077_10_gram67 : Tree 12 := .close 27 0x219691a461a4a1949164a1838163a3b761746130b3a863a860a8a3b7a08374ba76a8b3a8a38787a6b4a6a37687bab4a9a9b8a6b876a8
private theorem box12077_10_gram67_checked : box12077_10_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram67_run (by decide +kernel)

private def box12077_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram66_right.bind (run row12077Orientation.signs 22 0xa1949164a1838163a3b76174613076a8b3a863a8a3b76032326087ba74bab4a9a9b8a6b8b3a860a8a387a083))).map Grid.toRows)
private def box12077_10_gram68_run0 : Option (Grid 12) := box12077_10_gram68_run0Rows.map Grid.ofRows
private theorem box12077_10_gram68_run0_eq : (box12077_10_gram66_right.bind (run row12077Orientation.signs 22 0xa1949164a1838163a3b76174613076a8b3a863a8a3b76032326087ba74bab4a9a9b8a6b8b3a860a8a387a083)) = box12077_10_gram68_run0 := by decide +kernel

private theorem box12077_10_gram68_run : box12077_10_gram66_right.bind (run row12077Orientation.signs 22 0xa1949164a1838163a3b76174613076a8b3a863a8a3b76032326087ba74bab4a9a9b8a6b8b3a860a8a387a083) = box12077_10_gram68_run0 :=
  box12077_10_gram68_run0_eq

def box12077_10_gram68 : Tree 12 := .close 22 0xa1949164a1838163a3b76174613076a8b3a863a8a3b76032326087ba74bab4a9a9b8a6b8b3a860a8a387a083
private theorem box12077_10_gram68_checked : box12077_10_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram68_run (by decide +kernel)

def box12077_10_gram66 : Tree 12 := .split 2 0x87baa6b8 8 10 (-47045584883691) box12077_10_gram67 box12077_10_gram68
private theorem box12077_10_gram66_checked : box12077_10_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box12077_10_gram66_run box12077_10_gram66_left_eq box12077_10_gram66_right_eq box12077_10_gram67_checked box12077_10_gram68_checked

private def box12077_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram65_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba))).map Grid.toRows)
private def box12077_10_gram69_run0 : Option (Grid 12) := box12077_10_gram69_run0Rows.map Grid.ofRows
private theorem box12077_10_gram69_run0_eq : (box12077_10_gram65_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba)) = box12077_10_gram69_run0 := by decide +kernel

private theorem box12077_10_gram69_run : box12077_10_gram65_right.bind (run row12077Orientation.signs 4 0x65b9b5a775a887ba) = box12077_10_gram69_run0 :=
  box12077_10_gram69_run0_eq

private def box12077_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram69_run0 0 0 8 10 (-47045584883691) false).map Grid.toRows)
private def box12077_10_gram69_left : Option (Grid 12) := box12077_10_gram69_leftRows.map Grid.ofRows
private theorem box12077_10_gram69_left_eq : splitChild? row12077Orientation.signs box12077_10_gram69_run0 0 0 8 10 (-47045584883691) false = box12077_10_gram69_left := by decide +kernel

private def box12077_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_10_gram69_run0 0 0 8 10 (-47045584883691) true).map Grid.toRows)
private def box12077_10_gram69_right : Option (Grid 12) := box12077_10_gram69_rightRows.map Grid.ofRows
private theorem box12077_10_gram69_right_eq : splitChild? row12077Orientation.signs box12077_10_gram69_run0 0 0 8 10 (-47045584883691) true = box12077_10_gram69_right := by decide +kernel

private def box12077_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram69_left.bind (run row12077Orientation.signs 32 0x917691a461a46174a1839172613063a860a8a3b781a772a5a194a0838173917275ba76a875a8b3a872a8a38792b682b672b6b286a286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8a685))).map Grid.toRows)
private def box12077_10_gram70_run0 : Option (Grid 12) := box12077_10_gram70_run0Rows.map Grid.ofRows
private theorem box12077_10_gram70_run0_eq : (box12077_10_gram69_left.bind (run row12077Orientation.signs 32 0x917691a461a46174a1839172613063a860a8a3b781a772a5a194a0838173917275ba76a875a8b3a872a8a38792b682b672b6b286a286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8a685)) = box12077_10_gram70_run0 := by decide +kernel

private def box12077_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram70_run0.bind (run row12077Orientation.signs 7 0x917691a461a46174a18391726130))).map Grid.toRows)
private def box12077_10_gram70_run32 : Option (Grid 12) := box12077_10_gram70_run32Rows.map Grid.ofRows
private theorem box12077_10_gram70_run32_eq : (box12077_10_gram70_run0.bind (run row12077Orientation.signs 7 0x917691a461a46174a18391726130)) = box12077_10_gram70_run32 := by decide +kernel

private theorem box12077_10_gram70_run : box12077_10_gram69_left.bind (run row12077Orientation.signs 39 0x917691a461a46174a1839172613063a860a8a3b781a772a5a194a0838173917275ba76a875a8b3a872a8a38792b682b672b6b286a286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8a685) = box12077_10_gram70_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x917691a461a46174a1839172613063a860a8a3b781a772a5a194a0838173917275ba76a875a8b3a872a8a38792b682b672b6b286a286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8a685 box12077_10_gram70_run0_eq (box12077_10_gram70_run32_eq)

def box12077_10_gram70 : Tree 12 := .close 39 0x917691a461a46174a1839172613063a860a8a3b781a772a5a194a0838173917275ba76a875a8b3a872a8a38792b682b672b6b286a286a376b295829597ba87ba74bab4a9a9b8a6b895b8b5a8a685
private theorem box12077_10_gram70_checked : box12077_10_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box12077_10_gram70_run (by decide +kernel)

private def box12077_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_10_gram69_right.bind (run row12077Orientation.signs 32 0x917691a461a4a1946174a183816391323260613093b8b3a863a860a8a3b7a0836032326076a8b3a860a8a3b7a37697ba87ba74bab4a9a9b8a6b8b3a8a387a083))).map Grid.toRows)
private def box12077_10_gram71_run0 : Option (Grid 12) := box12077_10_gram71_run0Rows.map Grid.ofRows
private theorem box12077_10_gram71_run0_eq : (box12077_10_gram69_right.bind (run row12077Orientation.signs 32 0x917691a461a4a1946174a183816391323260613093b8b3a863a860a8a3b7a0836032326076a8b3a860a8a3b7a37697ba87ba74bab4a9a9b8a6b8b3a8a387a083)) = box12077_10_gram71_run0 := by decide +kernel

private theorem box12077_10_gram71_run : box12077_10_gram69_right.bind (run row12077Orientation.signs 32 0x917691a461a4a1946174a183816391323260613093b8b3a863a860a8a3b7a0836032326076a8b3a860a8a3b7a37697ba87ba74bab4a9a9b8a6b8b3a8a387a083) = box12077_10_gram71_run0 :=
  box12077_10_gram71_run0_eq

def box12077_10_gram71 : Tree 12 := .close 32 0x917691a461a4a1946174a183816391323260613093b8b3a863a860a8a3b7a0836032326076a8b3a860a8a3b7a37697ba87ba74bab4a9a9b8a6b8b3a8a387a083
private theorem box12077_10_gram71_checked : box12077_10_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box12077_10_gram71_run (by decide +kernel)

def box12077_10_gram69 : Tree 12 := .split 4 0x65b9b5a775a887ba 8 10 (-47045584883691) box12077_10_gram70 box12077_10_gram71
private theorem box12077_10_gram69_checked : box12077_10_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram69_run box12077_10_gram69_left_eq box12077_10_gram69_right_eq box12077_10_gram70_checked box12077_10_gram71_checked

def box12077_10_gram65 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-139059443395828) box12077_10_gram66 box12077_10_gram69
private theorem box12077_10_gram65_checked : box12077_10_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram65_run box12077_10_gram65_left_eq box12077_10_gram65_right_eq box12077_10_gram66_checked box12077_10_gram69_checked

def box12077_10_gram57 : Tree 12 := .split 0 0x0 8 10 (-69685450903132) box12077_10_gram58 box12077_10_gram65
theorem box12077_10_gram57_checked : box12077_10_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_10_gram57_run box12077_10_gram57_left_eq box12077_10_gram57_right_eq box12077_10_gram58_checked box12077_10_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11.Bounds

/-! # Gram checks for row 12077 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_11_gram59_run : box12077_11_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram19_right

private def box12077_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram19_right 0 0 8 10 (-70274246969372) false).map Grid.toRows)
private def box12077_11_gram59_left : Option (Grid 12) := box12077_11_gram59_leftRows.map Grid.ofRows
private theorem box12077_11_gram59_left_eq : splitChild? row12077Orientation.signs box12077_11_gram19_right 0 0 8 10 (-70274246969372) false = box12077_11_gram59_left := by decide +kernel

private def box12077_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram19_right 0 0 8 10 (-70274246969372) true).map Grid.toRows)
private def box12077_11_gram59_right : Option (Grid 12) := box12077_11_gram59_rightRows.map Grid.ofRows
private theorem box12077_11_gram59_right_eq : splitChild? row12077Orientation.signs box12077_11_gram19_right 0 0 8 10 (-70274246969372) true = box12077_11_gram59_right := by decide +kernel

private def box12077_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram59_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_11_gram60_run0 : Option (Grid 12) := box12077_11_gram60_run0Rows.map Grid.ofRows
private theorem box12077_11_gram60_run0_eq : (box12077_11_gram59_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_11_gram60_run0 := by decide +kernel

private theorem box12077_11_gram60_run : box12077_11_gram59_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_11_gram60_run0 :=
  box12077_11_gram60_run0_eq

private def box12077_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram60_run0 0 0 10 11 (-139699185165479) false).map Grid.toRows)
private def box12077_11_gram60_left : Option (Grid 12) := box12077_11_gram60_leftRows.map Grid.ofRows
private theorem box12077_11_gram60_left_eq : splitChild? row12077Orientation.signs box12077_11_gram60_run0 0 0 10 11 (-139699185165479) false = box12077_11_gram60_left := by decide +kernel

private def box12077_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram60_run0 0 0 10 11 (-139699185165479) true).map Grid.toRows)
private def box12077_11_gram60_right : Option (Grid 12) := box12077_11_gram60_rightRows.map Grid.ofRows
private theorem box12077_11_gram60_right_eq : splitChild? row12077Orientation.signs box12077_11_gram60_run0 0 0 10 11 (-139699185165479) true = box12077_11_gram60_right := by decide +kernel

private theorem box12077_11_gram61_run : box12077_11_gram60_left.bind (run row12077Orientation.signs 0 0x0) = box12077_11_gram60_left :=
  run_from_zero row12077Orientation.signs 0 box12077_11_gram60_left

private def box12077_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram60_left 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box12077_11_gram61_left : Option (Grid 12) := box12077_11_gram61_leftRows.map Grid.ofRows
private theorem box12077_11_gram61_left_eq : splitChild? row12077Orientation.signs box12077_11_gram60_left 0 0 8 10 (-92663385251509) false = box12077_11_gram61_left := by decide +kernel

private def box12077_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram60_left 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box12077_11_gram61_right : Option (Grid 12) := box12077_11_gram61_rightRows.map Grid.ofRows
private theorem box12077_11_gram61_right_eq : splitChild? row12077Orientation.signs box12077_11_gram60_left 0 0 8 10 (-92663385251509) true = box12077_11_gram61_right := by decide +kernel

private def box12077_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram61_left.bind (run row12077Orientation.signs 32 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba859385a285a194917297ba72a9a9b895b853b8a2b8b5a875a8b3a792b6b286a8b5b2958295ba8595b8b5a8b58665a8658282a6a37697ba87baa9b8a6b853a8a285))).map Grid.toRows)
private def box12077_11_gram62_run0 : Option (Grid 12) := box12077_11_gram62_run0Rows.map Grid.ofRows
private theorem box12077_11_gram62_run0_eq : (box12077_11_gram61_left.bind (run row12077Orientation.signs 32 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba859385a285a194917297ba72a9a9b895b853b8a2b8b5a875a8b3a792b6b286a8b5b2958295ba8595b8b5a8b58665a8658282a6a37697ba87baa9b8a6b853a8a285)) = box12077_11_gram62_run0 := by decide +kernel

private def box12077_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram62_run0.bind (run row12077Orientation.signs 22 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba85))).map Grid.toRows)
private def box12077_11_gram62_run32 : Option (Grid 12) := box12077_11_gram62_run32Rows.map Grid.ofRows
private theorem box12077_11_gram62_run32_eq : (box12077_11_gram62_run0.bind (run row12077Orientation.signs 22 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba85)) = box12077_11_gram62_run32 := by decide +kernel

private theorem box12077_11_gram62_run : box12077_11_gram61_left.bind (run row12077Orientation.signs 54 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba859385a285a194917297ba72a9a9b895b853b8a2b8b5a875a8b3a792b6b286a8b5b2958295ba8595b8b5a8b58665a8658282a6a37697ba87baa9b8a6b853a8a285) = box12077_11_gram62_run32 :=
  run_from_eq row12077Orientation.signs 32 22 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba859385a285a194917297ba72a9a9b895b853b8a2b8b5a875a8b3a792b6b286a8b5b2958295ba8595b8b5a8b58665a8658282a6a37697ba87baa9b8a6b853a8a285 box12077_11_gram62_run0_eq (box12077_11_gram62_run32_eq)

def box12077_11_gram62 : Tree 12 := .close 54 0x321021a9a9b832b8b3a791a7b385a385a285a19491a25392938221303210219792b682b6b29582957295ba859385a285a194917297ba72a9a9b895b853b8a2b8b5a875a8b3a792b6b286a8b5b2958295ba8595b8b5a8b58665a8658282a6a37697ba87baa9b8a6b853a8a285
private theorem box12077_11_gram62_checked : box12077_11_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram62_run (by decide +kernel)

private def box12077_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram61_right.bind (run row12077Orientation.signs 20 0x72a892b6a28582b6b586b286b295829595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8))).map Grid.toRows)
private def box12077_11_gram63_run0 : Option (Grid 12) := box12077_11_gram63_run0Rows.map Grid.ofRows
private theorem box12077_11_gram63_run0_eq : (box12077_11_gram61_right.bind (run row12077Orientation.signs 20 0x72a892b6a28582b6b586b286b295829595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8)) = box12077_11_gram63_run0 := by decide +kernel

private theorem box12077_11_gram63_run : box12077_11_gram61_right.bind (run row12077Orientation.signs 20 0x72a892b6a28582b6b586b286b295829595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8) = box12077_11_gram63_run0 :=
  box12077_11_gram63_run0_eq

private def box12077_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram63_run0 0 0 10 11 (-151119506641517) false).map Grid.toRows)
private def box12077_11_gram63_left : Option (Grid 12) := box12077_11_gram63_leftRows.map Grid.ofRows
private theorem box12077_11_gram63_left_eq : splitChild? row12077Orientation.signs box12077_11_gram63_run0 0 0 10 11 (-151119506641517) false = box12077_11_gram63_left := by decide +kernel

private def box12077_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram63_run0 0 0 10 11 (-151119506641517) true).map Grid.toRows)
private def box12077_11_gram63_right : Option (Grid 12) := box12077_11_gram63_rightRows.map Grid.ofRows
private theorem box12077_11_gram63_right_eq : splitChild? row12077Orientation.signs box12077_11_gram63_run0 0 0 10 11 (-151119506641517) true = box12077_11_gram63_right := by decide +kernel

private def box12077_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram63_left.bind (run row12077Orientation.signs 17 0x71947183974191ba81bab1a7b194a194b173917297ba87ba74bab4a972a9a9b8b3a7))).map Grid.toRows)
private def box12077_11_gram64_run0 : Option (Grid 12) := box12077_11_gram64_run0Rows.map Grid.ofRows
private theorem box12077_11_gram64_run0_eq : (box12077_11_gram63_left.bind (run row12077Orientation.signs 17 0x71947183974191ba81bab1a7b194a194b173917297ba87ba74bab4a972a9a9b8b3a7)) = box12077_11_gram64_run0 := by decide +kernel

private theorem box12077_11_gram64_run : box12077_11_gram63_left.bind (run row12077Orientation.signs 17 0x71947183974191ba81bab1a7b194a194b173917297ba87ba74bab4a972a9a9b8b3a7) = box12077_11_gram64_run0 :=
  box12077_11_gram64_run0_eq

def box12077_11_gram64 : Tree 12 := .close 17 0x71947183974191ba81bab1a7b194a194b173917297ba87ba74bab4a972a9a9b8b3a7
private theorem box12077_11_gram64_checked : box12077_11_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram64_run (by decide +kernel)

private def box12077_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram63_right.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6a8b5a2b587a572a5b295729597ba87ba75baa9b895b8a2b8b5a875a8a8b5))).map Grid.toRows)
private def box12077_11_gram65_run0 : Option (Grid 12) := box12077_11_gram65_run0Rows.map Grid.ofRows
private theorem box12077_11_gram65_run0_eq : (box12077_11_gram63_right.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6a8b5a2b587a572a5b295729597ba87ba75baa9b895b8a2b8b5a875a8a8b5)) = box12077_11_gram65_run0 := by decide +kernel

private theorem box12077_11_gram65_run : box12077_11_gram63_right.bind (run row12077Orientation.signs 21 0x312032a82197a38792b682b6a8b5a2b587a572a5b295729597ba87ba75baa9b895b8a2b8b5a875a8a8b5) = box12077_11_gram65_run0 :=
  box12077_11_gram65_run0_eq

def box12077_11_gram65 : Tree 12 := .close 21 0x312032a82197a38792b682b6a8b5a2b587a572a5b295729597ba87ba75baa9b895b8a2b8b5a875a8a8b5
private theorem box12077_11_gram65_checked : box12077_11_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram65_run (by decide +kernel)

def box12077_11_gram63 : Tree 12 := .split 20 0x72a892b6a28582b6b586b286b295829595b865b8b5a8b5a7658275a882a6a286a37697ba87baa6b8 10 11 (-151119506641517) box12077_11_gram64 box12077_11_gram65
private theorem box12077_11_gram63_checked : box12077_11_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram63_run box12077_11_gram63_left_eq box12077_11_gram63_right_eq box12077_11_gram64_checked box12077_11_gram65_checked

def box12077_11_gram61 : Tree 12 := .split 0 0x0 8 10 (-92663385251509) box12077_11_gram62 box12077_11_gram63
private theorem box12077_11_gram61_checked : box12077_11_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram61_run box12077_11_gram61_left_eq box12077_11_gram61_right_eq box12077_11_gram62_checked box12077_11_gram63_checked

private def box12077_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram60_right.bind (run row12077Orientation.signs 8 0x82a6a685658282a6a68582a5a286a6b8))).map Grid.toRows)
private def box12077_11_gram66_run0 : Option (Grid 12) := box12077_11_gram66_run0Rows.map Grid.ofRows
private theorem box12077_11_gram66_run0_eq : (box12077_11_gram60_right.bind (run row12077Orientation.signs 8 0x82a6a685658282a6a68582a5a286a6b8)) = box12077_11_gram66_run0 := by decide +kernel

private theorem box12077_11_gram66_run : box12077_11_gram60_right.bind (run row12077Orientation.signs 8 0x82a6a685658282a6a68582a5a286a6b8) = box12077_11_gram66_run0 :=
  box12077_11_gram66_run0_eq

private def box12077_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram66_run0 0 0 8 10 (-92663385251509) false).map Grid.toRows)
private def box12077_11_gram66_left : Option (Grid 12) := box12077_11_gram66_leftRows.map Grid.ofRows
private theorem box12077_11_gram66_left_eq : splitChild? row12077Orientation.signs box12077_11_gram66_run0 0 0 8 10 (-92663385251509) false = box12077_11_gram66_left := by decide +kernel

private def box12077_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram66_run0 0 0 8 10 (-92663385251509) true).map Grid.toRows)
private def box12077_11_gram66_right : Option (Grid 12) := box12077_11_gram66_rightRows.map Grid.ofRows
private theorem box12077_11_gram66_right_eq : splitChild? row12077Orientation.signs box12077_11_gram66_run0 0 0 8 10 (-92663385251509) true = box12077_11_gram66_right := by decide +kernel

private def box12077_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram66_left.bind (run row12077Orientation.signs 3 0xa8b6a6856582))).map Grid.toRows)
private def box12077_11_gram67_run0 : Option (Grid 12) := box12077_11_gram67_run0Rows.map Grid.ofRows
private theorem box12077_11_gram67_run0_eq : (box12077_11_gram66_left.bind (run row12077Orientation.signs 3 0xa8b6a6856582)) = box12077_11_gram67_run0 := by decide +kernel

private theorem box12077_11_gram67_run : box12077_11_gram66_left.bind (run row12077Orientation.signs 3 0xa8b6a6856582) = box12077_11_gram67_run0 :=
  box12077_11_gram67_run0_eq

def box12077_11_gram67 : Tree 12 := .close 3 0xa8b6a6856582
private theorem box12077_11_gram67_checked : box12077_11_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram67_run (by decide +kernel)

private def box12077_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram66_right.bind (run row12077Orientation.signs 7 0x86a5a6b865a8a8b6a685658282a6))).map Grid.toRows)
private def box12077_11_gram68_run0 : Option (Grid 12) := box12077_11_gram68_run0Rows.map Grid.ofRows
private theorem box12077_11_gram68_run0_eq : (box12077_11_gram66_right.bind (run row12077Orientation.signs 7 0x86a5a6b865a8a8b6a685658282a6)) = box12077_11_gram68_run0 := by decide +kernel

private theorem box12077_11_gram68_run : box12077_11_gram66_right.bind (run row12077Orientation.signs 7 0x86a5a6b865a8a8b6a685658282a6) = box12077_11_gram68_run0 :=
  box12077_11_gram68_run0_eq

def box12077_11_gram68 : Tree 12 := .close 7 0x86a5a6b865a8a8b6a685658282a6
private theorem box12077_11_gram68_checked : box12077_11_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram68_run (by decide +kernel)

def box12077_11_gram66 : Tree 12 := .split 8 0x82a6a685658282a6a68582a5a286a6b8 8 10 (-92663385251509) box12077_11_gram67 box12077_11_gram68
private theorem box12077_11_gram66_checked : box12077_11_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram66_run box12077_11_gram66_left_eq box12077_11_gram66_right_eq box12077_11_gram67_checked box12077_11_gram68_checked

def box12077_11_gram60 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-139699185165479) box12077_11_gram61 box12077_11_gram66
private theorem box12077_11_gram60_checked : box12077_11_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram60_run box12077_11_gram60_left_eq box12077_11_gram60_right_eq box12077_11_gram61_checked box12077_11_gram66_checked

private def box12077_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram59_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_11_gram69_run0 : Option (Grid 12) := box12077_11_gram69_run0Rows.map Grid.ofRows
private theorem box12077_11_gram69_run0_eq : (box12077_11_gram59_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_11_gram69_run0 := by decide +kernel

private theorem box12077_11_gram69_run : box12077_11_gram59_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_11_gram69_run0 :=
  box12077_11_gram69_run0_eq

private def box12077_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram69_run0 0 0 10 11 (-139699185165479) false).map Grid.toRows)
private def box12077_11_gram69_left : Option (Grid 12) := box12077_11_gram69_leftRows.map Grid.ofRows
private theorem box12077_11_gram69_left_eq : splitChild? row12077Orientation.signs box12077_11_gram69_run0 0 0 10 11 (-139699185165479) false = box12077_11_gram69_left := by decide +kernel

private def box12077_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram69_run0 0 0 10 11 (-139699185165479) true).map Grid.toRows)
private def box12077_11_gram69_right : Option (Grid 12) := box12077_11_gram69_rightRows.map Grid.ofRows
private theorem box12077_11_gram69_right_eq : splitChild? row12077Orientation.signs box12077_11_gram69_run0 0 0 10 11 (-139699185165479) true = box12077_11_gram69_right := by decide +kernel

private def box12077_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram69_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8))).map Grid.toRows)
private def box12077_11_gram70_run0 : Option (Grid 12) := box12077_11_gram70_run0Rows.map Grid.ofRows
private theorem box12077_11_gram70_run0_eq : (box12077_11_gram69_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8)) = box12077_11_gram70_run0 := by decide +kernel

private theorem box12077_11_gram70_run : box12077_11_gram69_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8) = box12077_11_gram70_run0 :=
  box12077_11_gram70_run0_eq

private def box12077_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram70_run0 0 0 8 10 (-47885108687235) false).map Grid.toRows)
private def box12077_11_gram70_left : Option (Grid 12) := box12077_11_gram70_leftRows.map Grid.ofRows
private theorem box12077_11_gram70_left_eq : splitChild? row12077Orientation.signs box12077_11_gram70_run0 0 0 8 10 (-47885108687235) false = box12077_11_gram70_left := by decide +kernel

private def box12077_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram70_run0 0 0 8 10 (-47885108687235) true).map Grid.toRows)
private def box12077_11_gram70_right : Option (Grid 12) := box12077_11_gram70_rightRows.map Grid.ofRows
private theorem box12077_11_gram70_right_eq : splitChild? row12077Orientation.signs box12077_11_gram70_run0 0 0 8 10 (-47885108687235) true = box12077_11_gram70_right := by decide +kernel

private def box12077_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram70_left.bind (run row12077Orientation.signs 32 0x90b5b095908590a440635062603240313260432063a860a8a0b742b643a670644031a3b743a6b3a863a8a3b7a0b876a8b3a8a38787a6b4a6b286a376b2958265b08487ba74ba84b9b4a9a9b8a6b895b865b876a8b5a884a6))).map Grid.toRows)
private def box12077_11_gram71_run0 : Option (Grid 12) := box12077_11_gram71_run0Rows.map Grid.ofRows
private theorem box12077_11_gram71_run0_eq : (box12077_11_gram70_left.bind (run row12077Orientation.signs 32 0x90b5b095908590a440635062603240313260432063a860a8a0b742b643a670644031a3b743a6b3a863a8a3b7a0b876a8b3a8a38787a6b4a6b286a376b2958265b08487ba74ba84b9b4a9a9b8a6b895b865b876a8b5a884a6)) = box12077_11_gram71_run0 := by decide +kernel

private def box12077_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram71_run0.bind (run row12077Orientation.signs 12 0x90b5b095908590a440635062603240313260432063a860a8))).map Grid.toRows)
private def box12077_11_gram71_run32 : Option (Grid 12) := box12077_11_gram71_run32Rows.map Grid.ofRows
private theorem box12077_11_gram71_run32_eq : (box12077_11_gram71_run0.bind (run row12077Orientation.signs 12 0x90b5b095908590a440635062603240313260432063a860a8)) = box12077_11_gram71_run32 := by decide +kernel

private theorem box12077_11_gram71_run : box12077_11_gram70_left.bind (run row12077Orientation.signs 44 0x90b5b095908590a440635062603240313260432063a860a8a0b742b643a670644031a3b743a6b3a863a8a3b7a0b876a8b3a8a38787a6b4a6b286a376b2958265b08487ba74ba84b9b4a9a9b8a6b895b865b876a8b5a884a6) = box12077_11_gram71_run32 :=
  run_from_eq row12077Orientation.signs 32 12 0x90b5b095908590a440635062603240313260432063a860a8a0b742b643a670644031a3b743a6b3a863a8a3b7a0b876a8b3a8a38787a6b4a6b286a376b2958265b08487ba74ba84b9b4a9a9b8a6b895b865b876a8b5a884a6 box12077_11_gram71_run0_eq (box12077_11_gram71_run32_eq)

def box12077_11_gram71 : Tree 12 := .close 44 0x90b5b095908590a440635062603240313260432063a860a8a0b742b643a670644031a3b743a6b3a863a8a3b7a0b876a8b3a8a38787a6b4a6b286a376b2958265b08487ba74ba84b9b4a9a9b8a6b895b865b876a8b5a884a6
private theorem box12077_11_gram71_checked : box12077_11_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram71_run (by decide +kernel)

private def box12077_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram70_right.bind (run row12077Orientation.signs 32 0x93212130321093b8b3a8a3b7219791a4a1837263816391726130b3a863a860a8a3b772a5213075a8b3a8a3b7a286a3766032326097ba87baa9b8a6b876a8b3a860a8a387a083))).map Grid.toRows)
private def box12077_11_gram72_run0 : Option (Grid 12) := box12077_11_gram72_run0Rows.map Grid.ofRows
private theorem box12077_11_gram72_run0_eq : (box12077_11_gram70_right.bind (run row12077Orientation.signs 32 0x93212130321093b8b3a8a3b7219791a4a1837263816391726130b3a863a860a8a3b772a5213075a8b3a8a3b7a286a3766032326097ba87baa9b8a6b876a8b3a860a8a387a083)) = box12077_11_gram72_run0 := by decide +kernel

private def box12077_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram72_run0.bind (run row12077Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box12077_11_gram72_run32 : Option (Grid 12) := box12077_11_gram72_run32Rows.map Grid.ofRows
private theorem box12077_11_gram72_run32_eq : (box12077_11_gram72_run0.bind (run row12077Orientation.signs 3 0x932121303210)) = box12077_11_gram72_run32 := by decide +kernel

private theorem box12077_11_gram72_run : box12077_11_gram70_right.bind (run row12077Orientation.signs 35 0x93212130321093b8b3a8a3b7219791a4a1837263816391726130b3a863a860a8a3b772a5213075a8b3a8a3b7a286a3766032326097ba87baa9b8a6b876a8b3a860a8a387a083) = box12077_11_gram72_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0x93212130321093b8b3a8a3b7219791a4a1837263816391726130b3a863a860a8a3b772a5213075a8b3a8a3b7a286a3766032326097ba87baa9b8a6b876a8b3a860a8a387a083 box12077_11_gram72_run0_eq (box12077_11_gram72_run32_eq)

def box12077_11_gram72 : Tree 12 := .close 35 0x93212130321093b8b3a8a3b7219791a4a1837263816391726130b3a863a860a8a3b772a5213075a8b3a8a3b7a286a3766032326097ba87baa9b8a6b876a8b3a860a8a387a083
private theorem box12077_11_gram72_checked : box12077_11_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram72_run (by decide +kernel)

def box12077_11_gram70 : Tree 12 := .split 5 0x65b9b5a775a887baa6b8 8 10 (-47885108687235) box12077_11_gram71 box12077_11_gram72
private theorem box12077_11_gram70_checked : box12077_11_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box12077_11_gram70_run box12077_11_gram70_left_eq box12077_11_gram70_right_eq box12077_11_gram71_checked box12077_11_gram72_checked

private def box12077_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram69_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8))).map Grid.toRows)
private def box12077_11_gram73_run0 : Option (Grid 12) := box12077_11_gram73_run0Rows.map Grid.ofRows
private theorem box12077_11_gram73_run0_eq : (box12077_11_gram69_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8)) = box12077_11_gram73_run0 := by decide +kernel

private theorem box12077_11_gram73_run : box12077_11_gram69_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a8a37687baa6b8) = box12077_11_gram73_run0 :=
  box12077_11_gram73_run0_eq

private def box12077_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram73_run0 0 0 8 10 (-47885108687235) false).map Grid.toRows)
private def box12077_11_gram73_left : Option (Grid 12) := box12077_11_gram73_leftRows.map Grid.ofRows
private theorem box12077_11_gram73_left_eq : splitChild? row12077Orientation.signs box12077_11_gram73_run0 0 0 8 10 (-47885108687235) false = box12077_11_gram73_left := by decide +kernel

private def box12077_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_11_gram73_run0 0 0 8 10 (-47885108687235) true).map Grid.toRows)
private def box12077_11_gram73_right : Option (Grid 12) := box12077_11_gram73_rightRows.map Grid.ofRows
private theorem box12077_11_gram73_right_eq : splitChild? row12077Orientation.signs box12077_11_gram73_run0 0 0 8 10 (-47885108687235) true = box12077_11_gram73_right := by decide +kernel

private def box12077_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram73_left.bind (run row12077Orientation.signs 32 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8a3b772a56032326075baa2b876a875a8b3a860a8a38792b682b672b687a6b286a376b2958295826597ba87ba74bab4a9a9b8a6b895b865b876a8b5a8a685a083))).map Grid.toRows)
private def box12077_11_gram74_run0 : Option (Grid 12) := box12077_11_gram74_run0Rows.map Grid.ofRows
private theorem box12077_11_gram74_run0_eq : (box12077_11_gram73_left.bind (run row12077Orientation.signs 32 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8a3b772a56032326075baa2b876a875a8b3a860a8a38792b682b672b687a6b286a376b2958295826597ba87ba74bab4a9a9b8a6b895b865b876a8b5a8a685a083)) = box12077_11_gram74_run0 := by decide +kernel

private def box12077_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram74_run0.bind (run row12077Orientation.signs 18 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8))).map Grid.toRows)
private def box12077_11_gram74_run32 : Option (Grid 12) := box12077_11_gram74_run32Rows.map Grid.ofRows
private theorem box12077_11_gram74_run32_eq : (box12077_11_gram74_run0.bind (run row12077Orientation.signs 18 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8)) = box12077_11_gram74_run32 := by decide +kernel

private theorem box12077_11_gram74_run : box12077_11_gram73_left.bind (run row12077Orientation.signs 50 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8a3b772a56032326075baa2b876a875a8b3a860a8a38792b682b672b687a6b286a376b2958295826597ba87ba74bab4a9a9b8a6b895b865b876a8b5a8a685a083) = box12077_11_gram74_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8a3b772a56032326075baa2b876a875a8b3a860a8a38792b682b672b687a6b286a376b2958295826597ba87ba74bab4a9a9b8a6b895b865b876a8b5a8a685a083 box12077_11_gram74_run0_eq (box12077_11_gram74_run32_eq)

def box12077_11_gram74 : Tree 12 := .close 50 0x61b9b1a861a86198b1a791a781a7b1a6b1a491a4a1946174a183816391726130213063a8a3b772a56032326075baa2b876a875a8b3a860a8a38792b682b672b687a6b286a376b2958295826597ba87ba74bab4a9a9b8a6b895b865b876a8b5a8a685a083
private theorem box12077_11_gram74_checked : box12077_11_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box12077_11_gram74_run (by decide +kernel)

private def box12077_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_11_gram73_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a194a183816391323260613093b8b3a863a8a3b760323260b3a860a8a3b7b4a9a9b8a6b8b3a8a387a083))).map Grid.toRows)
private def box12077_11_gram75_run0 : Option (Grid 12) := box12077_11_gram75_run0Rows.map Grid.ofRows
private theorem box12077_11_gram75_run0_eq : (box12077_11_gram73_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a194a183816391323260613093b8b3a863a8a3b760323260b3a860a8a3b7b4a9a9b8a6b8b3a8a387a083)) = box12077_11_gram75_run0 := by decide +kernel

private theorem box12077_11_gram75_run : box12077_11_gram73_right.bind (run row12077Orientation.signs 24 0xb1a7b1a6b1a4a194a183816391323260613093b8b3a863a8a3b760323260b3a860a8a3b7b4a9a9b8a6b8b3a8a387a083) = box12077_11_gram75_run0 :=
  box12077_11_gram75_run0_eq

def box12077_11_gram75 : Tree 12 := .close 24 0xb1a7b1a6b1a4a194a183816391323260613093b8b3a863a8a3b760323260b3a860a8a3b7b4a9a9b8a6b8b3a8a387a083
private theorem box12077_11_gram75_checked : box12077_11_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box12077_11_gram75_run (by decide +kernel)

def box12077_11_gram73 : Tree 12 := .split 6 0x65b9b5a775a8a37687baa6b8 8 10 (-47885108687235) box12077_11_gram74 box12077_11_gram75
private theorem box12077_11_gram73_checked : box12077_11_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram73_run box12077_11_gram73_left_eq box12077_11_gram73_right_eq box12077_11_gram74_checked box12077_11_gram75_checked

def box12077_11_gram69 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-139699185165479) box12077_11_gram70 box12077_11_gram73
private theorem box12077_11_gram69_checked : box12077_11_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram69_run box12077_11_gram69_left_eq box12077_11_gram69_right_eq box12077_11_gram70_checked box12077_11_gram73_checked

def box12077_11_gram59 : Tree 12 := .split 0 0x0 8 10 (-70274246969372) box12077_11_gram60 box12077_11_gram69
theorem box12077_11_gram59_checked : box12077_11_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_11_gram59_run box12077_11_gram59_left_eq box12077_11_gram59_right_eq box12077_11_gram60_checked box12077_11_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

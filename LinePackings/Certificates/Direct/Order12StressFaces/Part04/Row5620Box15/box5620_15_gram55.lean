module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_15_gram55_run : box5620_15_gram54_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram54_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram54_left

private def box5620_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_left 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5620_15_gram55_left : Option (Grid 12) := box5620_15_gram55_leftRows.map Grid.ofRows
private theorem box5620_15_gram55_left_eq : splitChild? row5620Orientation.signs box5620_15_gram54_left 0 0 1 9 (49814668364048) false = box5620_15_gram55_left := by decide +kernel

private def box5620_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram54_left 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5620_15_gram55_right : Option (Grid 12) := box5620_15_gram55_rightRows.map Grid.ofRows
private theorem box5620_15_gram55_right_eq : splitChild? row5620Orientation.signs box5620_15_gram54_left 0 0 1 9 (49814668364048) true = box5620_15_gram55_right := by decide +kernel

private theorem box5620_15_gram56_run : box5620_15_gram55_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram55_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram55_left

private def box5620_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram55_left 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram56_left : Option (Grid 12) := box5620_15_gram56_leftRows.map Grid.ofRows
private theorem box5620_15_gram56_left_eq : splitChild? row5620Orientation.signs box5620_15_gram55_left 0 0 3 9 (-150257105227325) false = box5620_15_gram56_left := by decide +kernel

private def box5620_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram55_left 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram56_right : Option (Grid 12) := box5620_15_gram56_rightRows.map Grid.ofRows
private theorem box5620_15_gram56_right_eq : splitChild? row5620Orientation.signs box5620_15_gram55_left 0 0 3 9 (-150257105227325) true = box5620_15_gram56_right := by decide +kernel

private def box5620_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram56_left.bind (run row5620Orientation.signs 4 0x7163769390639031))).map Grid.toRows)
private def box5620_15_gram57_run0 : Option (Grid 12) := box5620_15_gram57_run0Rows.map Grid.ofRows
private theorem box5620_15_gram57_run0_eq : (box5620_15_gram56_left.bind (run row5620Orientation.signs 4 0x7163769390639031)) = box5620_15_gram57_run0 := by decide +kernel

private theorem box5620_15_gram57_run : box5620_15_gram56_left.bind (run row5620Orientation.signs 4 0x7163769390639031) = box5620_15_gram57_run0 :=
  box5620_15_gram57_run0_eq

private def box5620_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram57_run0 0 0 7 9 (-153504330869491) false).map Grid.toRows)
private def box5620_15_gram57_left : Option (Grid 12) := box5620_15_gram57_leftRows.map Grid.ofRows
private theorem box5620_15_gram57_left_eq : splitChild? row5620Orientation.signs box5620_15_gram57_run0 0 0 7 9 (-153504330869491) false = box5620_15_gram57_left := by decide +kernel

private def box5620_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram57_run0 0 0 7 9 (-153504330869491) true).map Grid.toRows)
private def box5620_15_gram57_right : Option (Grid 12) := box5620_15_gram57_rightRows.map Grid.ofRows
private theorem box5620_15_gram57_right_eq : splitChild? row5620Orientation.signs box5620_15_gram57_run0 0 0 7 9 (-153504330869491) true = box5620_15_gram57_right := by decide +kernel

private def box5620_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram57_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397))).map Grid.toRows)
private def box5620_15_gram58_run0 : Option (Grid 12) := box5620_15_gram58_run0Rows.map Grid.ofRows
private theorem box5620_15_gram58_run0_eq : (box5620_15_gram57_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397)) = box5620_15_gram58_run0 := by decide +kernel

private theorem box5620_15_gram58_run : box5620_15_gram57_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397) = box5620_15_gram58_run0 :=
  box5620_15_gram58_run0_eq

private def box5620_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram58_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram58_left : Option (Grid 12) := box5620_15_gram58_leftRows.map Grid.ofRows
private theorem box5620_15_gram58_left_eq : splitChild? row5620Orientation.signs box5620_15_gram58_run0 0 0 1 9 (39845520158825) false = box5620_15_gram58_left := by decide +kernel

private def box5620_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram58_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram58_right : Option (Grid 12) := box5620_15_gram58_rightRows.map Grid.ofRows
private theorem box5620_15_gram58_right_eq : splitChild? row5620Orientation.signs box5620_15_gram58_run0 0 0 1 9 (39845520158825) true = box5620_15_gram58_right := by decide +kernel

private def box5620_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram58_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a29261904140312190a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_15_gram59_run0 : Option (Grid 12) := box5620_15_gram59_run0Rows.map Grid.ofRows
private theorem box5620_15_gram59_run0_eq : (box5620_15_gram58_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a29261904140312190a29595a24391a291926190312190)) = box5620_15_gram59_run0 := by decide +kernel

private def box5620_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram59_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a2926190414031))).map Grid.toRows)
private def box5620_15_gram59_run8 : Option (Grid 12) := box5620_15_gram59_run8Rows.map Grid.ofRows
private theorem box5620_15_gram59_run8_eq : (box5620_15_gram59_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a2926190414031)) = box5620_15_gram59_run8 := by decide +kernel

private def box5620_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram59_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261))).map Grid.toRows)
private def box5620_15_gram59_run16 : Option (Grid 12) := box5620_15_gram59_run16Rows.map Grid.ofRows
private theorem box5620_15_gram59_run16_eq : (box5620_15_gram59_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261)) = box5620_15_gram59_run16 := by decide +kernel

private def box5620_15_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram59_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a29192619521219051203210))).map Grid.toRows)
private def box5620_15_gram59_run24 : Option (Grid 12) := box5620_15_gram59_run24Rows.map Grid.ofRows
private theorem box5620_15_gram59_run24_eq : (box5620_15_gram59_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a29192619521219051203210)) = box5620_15_gram59_run24 := by decide +kernel

private def box5620_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram59_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062))).map Grid.toRows)
private def box5620_15_gram59_run32 : Option (Grid 12) := box5620_15_gram59_run32Rows.map Grid.ofRows
private theorem box5620_15_gram59_run32_eq : (box5620_15_gram59_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919521512051a9a29595a25062)) = box5620_15_gram59_run32 := by decide +kernel

private def box5620_15_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram59_run32.bind (run row5620Orientation.signs 4 0x72a992a5a2957293))).map Grid.toRows)
private def box5620_15_gram59_run40 : Option (Grid 12) := box5620_15_gram59_run40Rows.map Grid.ofRows
private theorem box5620_15_gram59_run40_eq : (box5620_15_gram59_run32.bind (run row5620Orientation.signs 4 0x72a992a5a2957293)) = box5620_15_gram59_run40 := by decide +kernel

private theorem box5620_15_gram59_run : box5620_15_gram58_left.bind (run row5620Orientation.signs 44 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a29261904140312190a29595a24391a291926190312190) = box5620_15_gram59_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a29261904140312190a29595a24391a291926190312190 box5620_15_gram59_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a2926190414031 box5620_15_gram59_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261 box5620_15_gram59_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a29192619521219051203210 box5620_15_gram59_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x72a992a5a295729395a2a2919521512051a9a29595a25062 box5620_15_gram59_run32_eq (box5620_15_gram59_run40_eq)))))

def box5620_15_gram59 : Tree 12 := .close 44 0x72a992a5a295729395a2a2919521512051a9a29595a25062a1326032a2919261952121905120321051a9a29595a25062a1326032a2919261326121903210a29595a29261904140312190a29595a24391a291926190312190
private theorem box5620_15_gram59_checked : box5620_15_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram59_run (by decide +kernel)

private def box5620_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram58_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram60_run0 : Option (Grid 12) := box5620_15_gram60_run0Rows.map Grid.ofRows
private theorem box5620_15_gram60_run0_eq : (box5620_15_gram58_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram60_run0 := by decide +kernel

private theorem box5620_15_gram60_run : box5620_15_gram58_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram60_run0 :=
  box5620_15_gram60_run0_eq

private def box5620_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram60_run0 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram60_left : Option (Grid 12) := box5620_15_gram60_leftRows.map Grid.ofRows
private theorem box5620_15_gram60_left_eq : splitChild? row5620Orientation.signs box5620_15_gram60_run0 0 0 3 9 (-160164063964344) false = box5620_15_gram60_left := by decide +kernel

private def box5620_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram60_run0 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram60_right : Option (Grid 12) := box5620_15_gram60_rightRows.map Grid.ofRows
private theorem box5620_15_gram60_right_eq : splitChild? row5620Orientation.signs box5620_15_gram60_run0 0 0 3 9 (-160164063964344) true = box5620_15_gram60_right := by decide +kernel

private def box5620_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram60_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram61_run0 : Option (Grid 12) := box5620_15_gram61_run0Rows.map Grid.ofRows
private theorem box5620_15_gram61_run0_eq : (box5620_15_gram60_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram61_run0 := by decide +kernel

private theorem box5620_15_gram61_run : box5620_15_gram60_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram61_run0 :=
  box5620_15_gram61_run0_eq

def box5620_15_gram61 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram61_checked : box5620_15_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram61_run (by decide +kernel)

private def box5620_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram60_right.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a06350622190a697a397769360939063))).map Grid.toRows)
private def box5620_15_gram62_run0 : Option (Grid 12) := box5620_15_gram62_run0Rows.map Grid.ofRows
private theorem box5620_15_gram62_run0_eq : (box5620_15_gram60_right.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a06350622190a697a397769360939063)) = box5620_15_gram62_run0 := by decide +kernel

private def box5620_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram62_run0.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163))).map Grid.toRows)
private def box5620_15_gram62_run8 : Option (Grid 12) := box5620_15_gram62_run8Rows.map Grid.ofRows
private theorem box5620_15_gram62_run8_eq : (box5620_15_gram62_run0.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163)) = box5620_15_gram62_run8 := by decide +kernel

private def box5620_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram62_run8.bind (run row5620Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box5620_15_gram62_run16 : Option (Grid 12) := box5620_15_gram62_run16Rows.map Grid.ofRows
private theorem box5620_15_gram62_run16_eq : (box5620_15_gram62_run8.bind (run row5620Orientation.signs 1 0x90a5)) = box5620_15_gram62_run16 := by decide +kernel

private theorem box5620_15_gram62_run : box5620_15_gram60_right.bind (run row5620Orientation.signs 17 0x90a550629521652151a051a9a176a1937163a06350622190a697a397769360939063) = box5620_15_gram62_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x90a550629521652151a051a9a176a1937163a06350622190a697a397769360939063 box5620_15_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x90a550629521652151a051a9a176a1937163 box5620_15_gram62_run8_eq (box5620_15_gram62_run16_eq))

def box5620_15_gram62 : Tree 12 := .close 17 0x90a550629521652151a051a9a176a1937163a06350622190a697a397769360939063
private theorem box5620_15_gram62_checked : box5620_15_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram62_run (by decide +kernel)

def box5620_15_gram60 : Tree 12 := .split 1 0x9031 3 9 (-160164063964344) box5620_15_gram61 box5620_15_gram62
private theorem box5620_15_gram60_checked : box5620_15_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram60_run box5620_15_gram60_left_eq box5620_15_gram60_right_eq box5620_15_gram61_checked box5620_15_gram62_checked

def box5620_15_gram58 : Tree 12 := .split 4 0xa176a193a697a397 1 9 (39845520158825) box5620_15_gram59 box5620_15_gram60
private theorem box5620_15_gram58_checked : box5620_15_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram58_run box5620_15_gram58_left_eq box5620_15_gram58_right_eq box5620_15_gram59_checked box5620_15_gram60_checked

private def box5620_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram57_right.bind (run row5620Orientation.signs 5 0xa193a1737163a3977693))).map Grid.toRows)
private def box5620_15_gram63_run0 : Option (Grid 12) := box5620_15_gram63_run0Rows.map Grid.ofRows
private theorem box5620_15_gram63_run0_eq : (box5620_15_gram57_right.bind (run row5620Orientation.signs 5 0xa193a1737163a3977693)) = box5620_15_gram63_run0 := by decide +kernel

private theorem box5620_15_gram63_run : box5620_15_gram57_right.bind (run row5620Orientation.signs 5 0xa193a1737163a3977693) = box5620_15_gram63_run0 :=
  box5620_15_gram63_run0_eq

private def box5620_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram63_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram63_left : Option (Grid 12) := box5620_15_gram63_leftRows.map Grid.ofRows
private theorem box5620_15_gram63_left_eq : splitChild? row5620Orientation.signs box5620_15_gram63_run0 0 0 1 9 (39845520158825) false = box5620_15_gram63_left := by decide +kernel

private def box5620_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram63_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram63_right : Option (Grid 12) := box5620_15_gram63_rightRows.map Grid.ofRows
private theorem box5620_15_gram63_right_eq : splitChild? row5620Orientation.signs box5620_15_gram63_run0 0 0 1 9 (39845520158825) true = box5620_15_gram63_right := by decide +kernel

private def box5620_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram63_left.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a2919261904140312190a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_15_gram64_run0 : Option (Grid 12) := box5620_15_gram64_run0Rows.map Grid.ofRows
private theorem box5620_15_gram64_run0_eq : (box5620_15_gram63_left.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a2919261904140312190a29595a24391a291926190312190)) = box5620_15_gram64_run0 := by decide +kernel

private def box5620_15_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram64_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a291926190414031))).map Grid.toRows)
private def box5620_15_gram64_run8 : Option (Grid 12) := box5620_15_gram64_run8Rows.map Grid.ofRows
private theorem box5620_15_gram64_run8_eq : (box5620_15_gram64_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a291926190414031)) = box5620_15_gram64_run8 := by decide +kernel

private def box5620_15_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram64_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a29192613261))).map Grid.toRows)
private def box5620_15_gram64_run16 : Option (Grid 12) := box5620_15_gram64_run16Rows.map Grid.ofRows
private theorem box5620_15_gram64_run16_eq : (box5620_15_gram64_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a29192613261)) = box5620_15_gram64_run16 := by decide +kernel

private def box5620_15_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram64_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120))).map Grid.toRows)
private def box5620_15_gram64_run24 : Option (Grid 12) := box5620_15_gram64_run24Rows.map Grid.ofRows
private theorem box5620_15_gram64_run24_eq : (box5620_15_gram64_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120)) = box5620_15_gram64_run24 := by decide +kernel

private def box5620_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram64_run24.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521))).map Grid.toRows)
private def box5620_15_gram64_run32 : Option (Grid 12) := box5620_15_gram64_run32Rows.map Grid.ofRows
private theorem box5620_15_gram64_run32_eq : (box5620_15_gram64_run24.bind (run row5620Orientation.signs 8 0x92a5a2919521219051a992a5a2919521)) = box5620_15_gram64_run32 := by decide +kernel

private theorem box5620_15_gram64_run : box5620_15_gram63_left.bind (run row5620Orientation.signs 40 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a2919261904140312190a29595a24391a291926190312190) = box5620_15_gram64_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a2919261904140312190a29595a24391a291926190312190 box5620_15_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a291926190414031 box5620_15_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a29192613261 box5620_15_gram64_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120 box5620_15_gram64_run24_eq (box5620_15_gram64_run32_eq))))

def box5620_15_gram64 : Tree 12 := .close 40 0x92a5a2919521219051a992a5a2919521512051a95062a1326032952121905120321051a95062a1326032a2919261326121903210a29595a2a2919261904140312190a29595a24391a291926190312190
private theorem box5620_15_gram64_checked : box5620_15_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram64_run (by decide +kernel)

private def box5620_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram63_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram65_run0 : Option (Grid 12) := box5620_15_gram65_run0Rows.map Grid.ofRows
private theorem box5620_15_gram65_run0_eq : (box5620_15_gram63_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram65_run0 := by decide +kernel

private theorem box5620_15_gram65_run : box5620_15_gram63_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram65_run0 :=
  box5620_15_gram65_run0_eq

private def box5620_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram65_run0 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram65_left : Option (Grid 12) := box5620_15_gram65_leftRows.map Grid.ofRows
private theorem box5620_15_gram65_left_eq : splitChild? row5620Orientation.signs box5620_15_gram65_run0 0 0 3 9 (-160164063964344) false = box5620_15_gram65_left := by decide +kernel

private def box5620_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram65_run0 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram65_right : Option (Grid 12) := box5620_15_gram65_rightRows.map Grid.ofRows
private theorem box5620_15_gram65_right_eq : splitChild? row5620Orientation.signs box5620_15_gram65_run0 0 0 3 9 (-160164063964344) true = box5620_15_gram65_right := by decide +kernel

private def box5620_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram65_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram66_run0 : Option (Grid 12) := box5620_15_gram66_run0Rows.map Grid.ofRows
private theorem box5620_15_gram66_run0_eq : (box5620_15_gram65_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram66_run0 := by decide +kernel

private theorem box5620_15_gram66_run : box5620_15_gram65_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram66_run0 :=
  box5620_15_gram66_run0_eq

def box5620_15_gram66 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram66_checked : box5620_15_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram66_run (by decide +kernel)

private def box5620_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram65_right.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a29192612190a697a3977693a193619360939063))).map Grid.toRows)
private def box5620_15_gram67_run0 : Option (Grid 12) := box5620_15_gram67_run0Rows.map Grid.ofRows
private theorem box5620_15_gram67_run0_eq : (box5620_15_gram65_right.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a29192612190a697a3977693a193619360939063)) = box5620_15_gram67_run0 := by decide +kernel

private def box5620_15_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram67_run0.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a2919261))).map Grid.toRows)
private def box5620_15_gram67_run8 : Option (Grid 12) := box5620_15_gram67_run8Rows.map Grid.ofRows
private theorem box5620_15_gram67_run8_eq : (box5620_15_gram67_run0.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a2919261)) = box5620_15_gram67_run8 := by decide +kernel

private def box5620_15_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram67_run8.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176))).map Grid.toRows)
private def box5620_15_gram67_run16 : Option (Grid 12) := box5620_15_gram67_run16Rows.map Grid.ofRows
private theorem box5620_15_gram67_run16_eq : (box5620_15_gram67_run8.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0219051a9a176)) = box5620_15_gram67_run16 := by decide +kernel

private theorem box5620_15_gram67_run : box5620_15_gram65_right.bind (run row5620Orientation.signs 24 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a29192612190a697a3977693a193619360939063) = box5620_15_gram67_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a29192612190a697a3977693a193619360939063 box5620_15_gram67_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a2919261 box5620_15_gram67_run8_eq (box5620_15_gram67_run16_eq))

def box5620_15_gram67 : Tree 12 := .close 24 0x90a550a2a291952151a0219051a9a176a295a1937163a06395a25062a29192612190a697a3977693a193619360939063
private theorem box5620_15_gram67_checked : box5620_15_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram67_run (by decide +kernel)

def box5620_15_gram65 : Tree 12 := .split 1 0x9031 3 9 (-160164063964344) box5620_15_gram66 box5620_15_gram67
private theorem box5620_15_gram65_checked : box5620_15_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram65_run box5620_15_gram65_left_eq box5620_15_gram65_right_eq box5620_15_gram66_checked box5620_15_gram67_checked

def box5620_15_gram63 : Tree 12 := .split 5 0xa193a1737163a3977693 1 9 (39845520158825) box5620_15_gram64 box5620_15_gram65
private theorem box5620_15_gram63_checked : box5620_15_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram63_run box5620_15_gram63_left_eq box5620_15_gram63_right_eq box5620_15_gram64_checked box5620_15_gram65_checked

def box5620_15_gram57 : Tree 12 := .split 4 0x7163769390639031 7 9 (-153504330869491) box5620_15_gram58 box5620_15_gram63
private theorem box5620_15_gram57_checked : box5620_15_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram57_run box5620_15_gram57_left_eq box5620_15_gram57_right_eq box5620_15_gram58_checked box5620_15_gram63_checked

private def box5620_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram56_right.bind (run row5620Orientation.signs 3 0xa193a3973296))).map Grid.toRows)
private def box5620_15_gram68_run0 : Option (Grid 12) := box5620_15_gram68_run0Rows.map Grid.ofRows
private theorem box5620_15_gram68_run0_eq : (box5620_15_gram56_right.bind (run row5620Orientation.signs 3 0xa193a3973296)) = box5620_15_gram68_run0 := by decide +kernel

private theorem box5620_15_gram68_run : box5620_15_gram56_right.bind (run row5620Orientation.signs 3 0xa193a3973296) = box5620_15_gram68_run0 :=
  box5620_15_gram68_run0_eq

private def box5620_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram68_run0 0 0 7 9 (-153504330869491) false).map Grid.toRows)
private def box5620_15_gram68_left : Option (Grid 12) := box5620_15_gram68_leftRows.map Grid.ofRows
private theorem box5620_15_gram68_left_eq : splitChild? row5620Orientation.signs box5620_15_gram68_run0 0 0 7 9 (-153504330869491) false = box5620_15_gram68_left := by decide +kernel

private def box5620_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram68_run0 0 0 7 9 (-153504330869491) true).map Grid.toRows)
private def box5620_15_gram68_right : Option (Grid 12) := box5620_15_gram68_rightRows.map Grid.ofRows
private theorem box5620_15_gram68_right_eq : splitChild? row5620Orientation.signs box5620_15_gram68_run0 0 0 7 9 (-153504330869491) true = box5620_15_gram68_right := by decide +kernel

private def box5620_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram68_left.bind (run row5620Orientation.signs 5 0x21303210a39790632130))).map Grid.toRows)
private def box5620_15_gram69_run0 : Option (Grid 12) := box5620_15_gram69_run0Rows.map Grid.ofRows
private theorem box5620_15_gram69_run0_eq : (box5620_15_gram68_left.bind (run row5620Orientation.signs 5 0x21303210a39790632130)) = box5620_15_gram69_run0 := by decide +kernel

private theorem box5620_15_gram69_run : box5620_15_gram68_left.bind (run row5620Orientation.signs 5 0x21303210a39790632130) = box5620_15_gram69_run0 :=
  box5620_15_gram69_run0_eq

private def box5620_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram69_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram69_left : Option (Grid 12) := box5620_15_gram69_leftRows.map Grid.ofRows
private theorem box5620_15_gram69_left_eq : splitChild? row5620Orientation.signs box5620_15_gram69_run0 0 0 1 9 (39845520158825) false = box5620_15_gram69_left := by decide +kernel

private def box5620_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram69_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram69_right : Option (Grid 12) := box5620_15_gram69_rightRows.map Grid.ofRows
private theorem box5620_15_gram69_right_eq : splitChild? row5620Orientation.signs box5620_15_gram69_run0 0 0 1 9 (39845520158825) true = box5620_15_gram69_right := by decide +kernel

private def box5620_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram69_left.bind (run row5620Orientation.signs 8 0x92a5952121305120921051a9a2935062a1326032329192619031))).map Grid.toRows)
private def box5620_15_gram70_run0 : Option (Grid 12) := box5620_15_gram70_run0Rows.map Grid.ofRows
private theorem box5620_15_gram70_run0_eq : (box5620_15_gram69_left.bind (run row5620Orientation.signs 8 0x92a5952121305120921051a9a2935062a1326032329192619031)) = box5620_15_gram70_run0 := by decide +kernel

private def box5620_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram70_run0.bind (run row5620Orientation.signs 5 0x92a59521213051209210))).map Grid.toRows)
private def box5620_15_gram70_run8 : Option (Grid 12) := box5620_15_gram70_run8Rows.map Grid.ofRows
private theorem box5620_15_gram70_run8_eq : (box5620_15_gram70_run0.bind (run row5620Orientation.signs 5 0x92a59521213051209210)) = box5620_15_gram70_run8 := by decide +kernel

private theorem box5620_15_gram70_run : box5620_15_gram69_left.bind (run row5620Orientation.signs 13 0x92a5952121305120921051a9a2935062a1326032329192619031) = box5620_15_gram70_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x92a5952121305120921051a9a2935062a1326032329192619031 box5620_15_gram70_run0_eq (box5620_15_gram70_run8_eq)

def box5620_15_gram70 : Tree 12 := .close 13 0x92a5952121305120921051a9a2935062a1326032329192619031
private theorem box5620_15_gram70_checked : box5620_15_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram70_run (by decide +kernel)

private def box5620_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram69_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a29261213032103296a295a29395a265929261213032103296a29595a2926121303296a2939261))).map Grid.toRows)
private def box5620_15_gram71_run0 : Option (Grid 12) := box5620_15_gram71_run0Rows.map Grid.ofRows
private theorem box5620_15_gram71_run0_eq : (box5620_15_gram69_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a29261213032103296a295a29395a265929261213032103296a29595a2926121303296a2939261)) = box5620_15_gram71_run0 := by decide +kernel

private def box5620_15_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram71_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a29261213032103296a295a29395a26592926121303210))).map Grid.toRows)
private def box5620_15_gram71_run8 : Option (Grid 12) := box5620_15_gram71_run8Rows.map Grid.ofRows
private theorem box5620_15_gram71_run8_eq : (box5620_15_gram71_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a29261213032103296a295a29395a26592926121303210)) = box5620_15_gram71_run8 := by decide +kernel

private def box5620_15_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram71_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a2926121303210))).map Grid.toRows)
private def box5620_15_gram71_run16 : Option (Grid 12) := box5620_15_gram71_run16Rows.map Grid.ofRows
private theorem box5620_15_gram71_run16_eq : (box5620_15_gram71_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a2926121303210)) = box5620_15_gram71_run16 := by decide +kernel

private theorem box5620_15_gram71_run : box5620_15_gram69_right.bind (run row5620Orientation.signs 24 0x213032103296a29595a29261213032103296a295a29395a265929261213032103296a29595a2926121303296a2939261) = box5620_15_gram71_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x213032103296a29595a29261213032103296a295a29395a265929261213032103296a29595a2926121303296a2939261 box5620_15_gram71_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x213032103296a29595a29261213032103296a295a29395a26592926121303210 box5620_15_gram71_run8_eq (box5620_15_gram71_run16_eq))

private def box5620_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram71_run16 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram71_left : Option (Grid 12) := box5620_15_gram71_leftRows.map Grid.ofRows
private theorem box5620_15_gram71_left_eq : splitChild? row5620Orientation.signs box5620_15_gram71_run16 0 0 3 9 (-140350146490306) false = box5620_15_gram71_left := by decide +kernel

private def box5620_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram71_run16 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram71_right : Option (Grid 12) := box5620_15_gram71_rightRows.map Grid.ofRows
private theorem box5620_15_gram71_right_eq : splitChild? row5620Orientation.signs box5620_15_gram71_run16 0 0 3 9 (-140350146490306) true = box5620_15_gram71_right := by decide +kernel

private def box5620_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram71_left.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697a3977693a29372939063506260323210))).map Grid.toRows)
private def box5620_15_gram72_run0 : Option (Grid 12) := box5620_15_gram72_run0Rows.map Grid.ofRows
private theorem box5620_15_gram72_run0_eq : (box5620_15_gram71_left.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697a3977693a29372939063506260323210)) = box5620_15_gram72_run0 := by decide +kernel

private def box5620_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram72_run0.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697))).map Grid.toRows)
private def box5620_15_gram72_run8 : Option (Grid 12) := box5620_15_gram72_run8Rows.map Grid.ofRows
private theorem box5620_15_gram72_run8_eq : (box5620_15_gram72_run0.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697)) = box5620_15_gram72_run8 := by decide +kernel

private def box5620_15_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram72_run8.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9))).map Grid.toRows)
private def box5620_15_gram72_run16 : Option (Grid 12) := box5620_15_gram72_run16Rows.map Grid.ofRows
private theorem box5620_15_gram72_run16_eq : (box5620_15_gram72_run8.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9)) = box5620_15_gram72_run16 := by decide +kernel

private def box5620_15_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram72_run16.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9))).map Grid.toRows)
private def box5620_15_gram72_run24 : Option (Grid 12) := box5620_15_gram72_run24Rows.map Grid.ofRows
private theorem box5620_15_gram72_run24_eq : (box5620_15_gram72_run16.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9)) = box5620_15_gram72_run24 := by decide +kernel

private def box5620_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram72_run24.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a07590))).map Grid.toRows)
private def box5620_15_gram72_run32 : Option (Grid 12) := box5620_15_gram72_run32Rows.map Grid.ofRows
private theorem box5620_15_gram72_run32_eq : (box5620_15_gram72_run24.bind (run row5620Orientation.signs 8 0x321032a921a9a29792a572a5a29595a2a152a291952151a07590)) = box5620_15_gram72_run32 := by decide +kernel

private def box5620_15_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram72_run32.bind (run row5620Orientation.signs 5 0x321032a921a9a29792a5))).map Grid.toRows)
private def box5620_15_gram72_run40 : Option (Grid 12) := box5620_15_gram72_run40Rows.map Grid.ofRows
private theorem box5620_15_gram72_run40_eq : (box5620_15_gram72_run32.bind (run row5620Orientation.signs 5 0x321032a921a9a29792a5)) = box5620_15_gram72_run40 := by decide +kernel

private theorem box5620_15_gram72_run : box5620_15_gram71_left.bind (run row5620Orientation.signs 45 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697a3977693a29372939063506260323210) = box5620_15_gram72_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697a3977693a29372939063506260323210 box5620_15_gram72_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697 box5620_15_gram72_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9 box5620_15_gram72_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9 box5620_15_gram72_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a921a9a29792a572a5a29595a2a152a291952151a07590 box5620_15_gram72_run32_eq (box5620_15_gram72_run40_eq)))))

def box5620_15_gram72 : Tree 12 := .close 45 0x321032a921a9a29792a572a5a29595a2a152a291952151a0759051a9a29595a2a132a291952151a051a9a295a06395a2a132a291952151a051a9a176a295a6937163a06395a2a132a697a3977693a29372939063506260323210
private theorem box5620_15_gram72_checked : box5620_15_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram72_run (by decide +kernel)

private def box5620_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram71_right.bind (run row5620Orientation.signs 8 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397a0972193a0635062a132603232919031))).map Grid.toRows)
private def box5620_15_gram73_run0 : Option (Grid 12) := box5620_15_gram73_run0Rows.map Grid.ofRows
private theorem box5620_15_gram73_run0_eq : (box5620_15_gram71_right.bind (run row5620Orientation.signs 8 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397a0972193a0635062a132603232919031)) = box5620_15_gram73_run0 := by decide +kernel

private def box5620_15_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram73_run0.bind (run row5620Orientation.signs 8 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397))).map Grid.toRows)
private def box5620_15_gram73_run8 : Option (Grid 12) := box5620_15_gram73_run8Rows.map Grid.ofRows
private theorem box5620_15_gram73_run8_eq : (box5620_15_gram73_run0.bind (run row5620Orientation.signs 8 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397)) = box5620_15_gram73_run8 := by decide +kernel

private def box5620_15_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram73_run8.bind (run row5620Orientation.signs 6 0xa25353a2a3925362a2916521))).map Grid.toRows)
private def box5620_15_gram73_run16 : Option (Grid 12) := box5620_15_gram73_run16Rows.map Grid.ofRows
private theorem box5620_15_gram73_run16_eq : (box5620_15_gram73_run8.bind (run row5620Orientation.signs 6 0xa25353a2a3925362a2916521)) = box5620_15_gram73_run16 := by decide +kernel

private theorem box5620_15_gram73_run : box5620_15_gram71_right.bind (run row5620Orientation.signs 22 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397a0972193a0635062a132603232919031) = box5620_15_gram73_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397a0972193a0635062a132603232919031 box5620_15_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 6 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397 box5620_15_gram73_run8_eq (box5620_15_gram73_run16_eq))

def box5620_15_gram73 : Tree 12 := .close 22 0xa25353a2a3925362a2916521a190213051209210321053a951a9a397a0972193a0635062a132603232919031
private theorem box5620_15_gram73_checked : box5620_15_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram73_run (by decide +kernel)

def box5620_15_gram71 : Tree 12 := .split 24 0x213032103296a29595a29261213032103296a295a29395a265929261213032103296a29595a2926121303296a2939261 3 9 (-140350146490306) box5620_15_gram72 box5620_15_gram73
private theorem box5620_15_gram71_checked : box5620_15_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram71_run box5620_15_gram71_left_eq box5620_15_gram71_right_eq box5620_15_gram72_checked box5620_15_gram73_checked

def box5620_15_gram69 : Tree 12 := .split 5 0x21303210a39790632130 1 9 (39845520158825) box5620_15_gram70 box5620_15_gram71
private theorem box5620_15_gram69_checked : box5620_15_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram69_run box5620_15_gram69_left_eq box5620_15_gram69_right_eq box5620_15_gram70_checked box5620_15_gram71_checked

private def box5620_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram68_right.bind (run row5620Orientation.signs 6 0x9063321021303210a3972130))).map Grid.toRows)
private def box5620_15_gram74_run0 : Option (Grid 12) := box5620_15_gram74_run0Rows.map Grid.ofRows
private theorem box5620_15_gram74_run0_eq : (box5620_15_gram68_right.bind (run row5620Orientation.signs 6 0x9063321021303210a3972130)) = box5620_15_gram74_run0 := by decide +kernel

private theorem box5620_15_gram74_run : box5620_15_gram68_right.bind (run row5620Orientation.signs 6 0x9063321021303210a3972130) = box5620_15_gram74_run0 :=
  box5620_15_gram74_run0_eq

private def box5620_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram74_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram74_left : Option (Grid 12) := box5620_15_gram74_leftRows.map Grid.ofRows
private theorem box5620_15_gram74_left_eq : splitChild? row5620Orientation.signs box5620_15_gram74_run0 0 0 1 9 (39845520158825) false = box5620_15_gram74_left := by decide +kernel

private def box5620_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram74_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram74_right : Option (Grid 12) := box5620_15_gram74_rightRows.map Grid.ofRows
private theorem box5620_15_gram74_right_eq : splitChild? row5620Orientation.signs box5620_15_gram74_run0 0 0 1 9 (39845520158825) true = box5620_15_gram74_right := by decide +kernel

private def box5620_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram74_left.bind (run row5620Orientation.signs 8 0x92a5952121305120921051a9a29321935062a1326032329192619031))).map Grid.toRows)
private def box5620_15_gram75_run0 : Option (Grid 12) := box5620_15_gram75_run0Rows.map Grid.ofRows
private theorem box5620_15_gram75_run0_eq : (box5620_15_gram74_left.bind (run row5620Orientation.signs 8 0x92a5952121305120921051a9a29321935062a1326032329192619031)) = box5620_15_gram75_run0 := by decide +kernel

private def box5620_15_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram75_run0.bind (run row5620Orientation.signs 6 0x92a5952121305120921051a9))).map Grid.toRows)
private def box5620_15_gram75_run8 : Option (Grid 12) := box5620_15_gram75_run8Rows.map Grid.ofRows
private theorem box5620_15_gram75_run8_eq : (box5620_15_gram75_run0.bind (run row5620Orientation.signs 6 0x92a5952121305120921051a9)) = box5620_15_gram75_run8 := by decide +kernel

private theorem box5620_15_gram75_run : box5620_15_gram74_left.bind (run row5620Orientation.signs 14 0x92a5952121305120921051a9a29321935062a1326032329192619031) = box5620_15_gram75_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x92a5952121305120921051a9a29321935062a1326032329192619031 box5620_15_gram75_run0_eq (box5620_15_gram75_run8_eq)

def box5620_15_gram75 : Tree 12 := .close 14 0x92a5952121305120921051a9a29321935062a1326032329192619031
private theorem box5620_15_gram75_checked : box5620_15_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram75_run (by decide +kernel)

private def box5620_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram74_right.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a29392612130321032969261213032969261))).map Grid.toRows)
private def box5620_15_gram76_run0 : Option (Grid 12) := box5620_15_gram76_run0Rows.map Grid.ofRows
private theorem box5620_15_gram76_run0_eq : (box5620_15_gram74_right.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a29392612130321032969261213032969261)) = box5620_15_gram76_run0 := by decide +kernel

private def box5620_15_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_run0.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a293))).map Grid.toRows)
private def box5620_15_gram76_run8 : Option (Grid 12) := box5620_15_gram76_run8Rows.map Grid.ofRows
private theorem box5620_15_gram76_run8_eq : (box5620_15_gram76_run0.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a293)) = box5620_15_gram76_run8 := by decide +kernel

private def box5620_15_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_run8.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a29261))).map Grid.toRows)
private def box5620_15_gram76_run16 : Option (Grid 12) := box5620_15_gram76_run16Rows.map Grid.ofRows
private theorem box5620_15_gram76_run16_eq : (box5620_15_gram76_run8.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a29261)) = box5620_15_gram76_run16 := by decide +kernel

private def box5620_15_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_run16.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a2))).map Grid.toRows)
private def box5620_15_gram76_run24 : Option (Grid 12) := box5620_15_gram76_run24Rows.map Grid.ofRows
private theorem box5620_15_gram76_run24_eq : (box5620_15_gram76_run16.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a2)) = box5620_15_gram76_run24 := by decide +kernel

private def box5620_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_run24.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2))).map Grid.toRows)
private def box5620_15_gram76_run32 : Option (Grid 12) := box5620_15_gram76_run32Rows.map Grid.ofRows
private theorem box5620_15_gram76_run32_eq : (box5620_15_gram76_run24.bind (run row5620Orientation.signs 8 0xa29595a2213032103296a295a29395a2)) = box5620_15_gram76_run32 := by decide +kernel

private theorem box5620_15_gram76_run : box5620_15_gram74_right.bind (run row5620Orientation.signs 40 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a29392612130321032969261213032969261) = box5620_15_gram76_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a29392612130321032969261213032969261 box5620_15_gram76_run0_eq (run_from_eq row5620Orientation.signs 8 24 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a293 box5620_15_gram76_run8_eq (run_from_eq row5620Orientation.signs 8 16 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a29261 box5620_15_gram76_run16_eq (run_from_eq row5620Orientation.signs 8 8 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a2 box5620_15_gram76_run24_eq (box5620_15_gram76_run32_eq))))

private def box5620_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram76_run32 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram76_left : Option (Grid 12) := box5620_15_gram76_leftRows.map Grid.ofRows
private theorem box5620_15_gram76_left_eq : splitChild? row5620Orientation.signs box5620_15_gram76_run32 0 0 3 9 (-140350146490306) false = box5620_15_gram76_left := by decide +kernel

private def box5620_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram76_run32 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram76_right : Option (Grid 12) := box5620_15_gram76_rightRows.map Grid.ofRows
private theorem box5620_15_gram76_right_eq : splitChild? row5620Orientation.signs box5620_15_gram76_run32 0 0 3 9 (-140350146490306) true = box5620_15_gram76_right := by decide +kernel

private def box5620_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_left.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a29382939843506260324391903153203210))).map Grid.toRows)
private def box5620_15_gram77_run0 : Option (Grid 12) := box5620_15_gram77_run0Rows.map Grid.ofRows
private theorem box5620_15_gram77_run0_eq : (box5620_15_gram76_left.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a29382939843506260324391903153203210)) = box5620_15_gram77_run0 := by decide +kernel

private def box5620_15_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run0.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a293))).map Grid.toRows)
private def box5620_15_gram77_run8 : Option (Grid 12) := box5620_15_gram77_run8Rows.map Grid.ofRows
private theorem box5620_15_gram77_run8_eq : (box5620_15_gram77_run0.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a293)) = box5620_15_gram77_run8 := by decide +kernel

private def box5620_15_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run8.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2))).map Grid.toRows)
private def box5620_15_gram77_run16 : Option (Grid 12) := box5620_15_gram77_run16Rows.map Grid.ofRows
private theorem box5620_15_gram77_run16_eq : (box5620_15_gram77_run8.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2)) = box5620_15_gram77_run16 := by decide +kernel

private def box5620_15_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run16.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a063))).map Grid.toRows)
private def box5620_15_gram77_run24 : Option (Grid 12) := box5620_15_gram77_run24Rows.map Grid.ofRows
private theorem box5620_15_gram77_run24_eq : (box5620_15_gram77_run16.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a063)) = box5620_15_gram77_run24 := by decide +kernel

private def box5620_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run24.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2))).map Grid.toRows)
private def box5620_15_gram77_run32 : Option (Grid 12) := box5620_15_gram77_run32Rows.map Grid.ofRows
private theorem box5620_15_gram77_run32_eq : (box5620_15_gram77_run24.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2)) = box5620_15_gram77_run32 := by decide +kernel

private def box5620_15_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run32.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a2))).map Grid.toRows)
private def box5620_15_gram77_run40 : Option (Grid 12) := box5620_15_gram77_run40Rows.map Grid.ofRows
private theorem box5620_15_gram77_run40_eq : (box5620_15_gram77_run32.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a2)) = box5620_15_gram77_run40 := by decide +kernel

private def box5620_15_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run40.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230))).map Grid.toRows)
private def box5620_15_gram77_run48 : Option (Grid 12) := box5620_15_gram77_run48Rows.map Grid.ofRows
private theorem box5620_15_gram77_run48_eq : (box5620_15_gram77_run40.bind (run row5620Orientation.signs 8 0x90a5504350a2549253625432a29142919521652151a04230)) = box5620_15_gram77_run48 := by decide +kernel

private def box5620_15_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram77_run48.bind (run row5620Orientation.signs 4 0x90a5504350a25492))).map Grid.toRows)
private def box5620_15_gram77_run56 : Option (Grid 12) := box5620_15_gram77_run56Rows.map Grid.ofRows
private theorem box5620_15_gram77_run56_eq : (box5620_15_gram77_run48.bind (run row5620Orientation.signs 4 0x90a5504350a25492)) = box5620_15_gram77_run56 := by decide +kernel

private theorem box5620_15_gram77_run : box5620_15_gram76_left.bind (run row5620Orientation.signs 60 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a29382939843506260324391903153203210) = box5620_15_gram77_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a29382939843506260324391903153203210 box5620_15_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a293 box5620_15_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2 box5620_15_gram77_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a063 box5620_15_gram77_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2 box5620_15_gram77_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a2 box5620_15_gram77_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x90a5504350a2549253625432a29142919521652151a04230 box5620_15_gram77_run48_eq (box5620_15_gram77_run56_eq)))))))

def box5620_15_gram77 : Tree 12 := .close 60 0x90a5504350a2549253625432a29142919521652151a04230213054a953a951a9329692a5a29595a26592a132a291952151a051a9a29595a2a132a291952151a051a9a2954283a06395a2a132a291a176a295a693716395a2a13240914031a39783967693a493a29382939843506260324391903153203210
private theorem box5620_15_gram77_checked : box5620_15_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram77_run (by decide +kernel)

private def box5620_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram76_right.bind (run row5620Orientation.signs 8 0x91a2a192a152a291a19021305120921051a9a06390635062a132603232919031))).map Grid.toRows)
private def box5620_15_gram78_run0 : Option (Grid 12) := box5620_15_gram78_run0Rows.map Grid.ofRows
private theorem box5620_15_gram78_run0_eq : (box5620_15_gram76_right.bind (run row5620Orientation.signs 8 0x91a2a192a152a291a19021305120921051a9a06390635062a132603232919031)) = box5620_15_gram78_run0 := by decide +kernel

private def box5620_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram78_run0.bind (run row5620Orientation.signs 8 0x91a2a192a152a291a190213051209210))).map Grid.toRows)
private def box5620_15_gram78_run8 : Option (Grid 12) := box5620_15_gram78_run8Rows.map Grid.ofRows
private theorem box5620_15_gram78_run8_eq : (box5620_15_gram78_run0.bind (run row5620Orientation.signs 8 0x91a2a192a152a291a190213051209210)) = box5620_15_gram78_run8 := by decide +kernel

private theorem box5620_15_gram78_run : box5620_15_gram76_right.bind (run row5620Orientation.signs 16 0x91a2a192a152a291a19021305120921051a9a06390635062a132603232919031) = box5620_15_gram78_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x91a2a192a152a291a19021305120921051a9a06390635062a132603232919031 box5620_15_gram78_run0_eq (box5620_15_gram78_run8_eq)

def box5620_15_gram78 : Tree 12 := .close 16 0x91a2a192a152a291a19021305120921051a9a06390635062a132603232919031
private theorem box5620_15_gram78_checked : box5620_15_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram78_run (by decide +kernel)

def box5620_15_gram76 : Tree 12 := .split 40 0xa29595a2213032103296a295a29395a2659242919261213032103296a29595a29261213032103296a295a29395a292612130321032969261213032103296a29392612130321032969261213032969261 3 9 (-140350146490306) box5620_15_gram77 box5620_15_gram78
private theorem box5620_15_gram76_checked : box5620_15_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram76_run box5620_15_gram76_left_eq box5620_15_gram76_right_eq box5620_15_gram77_checked box5620_15_gram78_checked

def box5620_15_gram74 : Tree 12 := .split 6 0x9063321021303210a3972130 1 9 (39845520158825) box5620_15_gram75 box5620_15_gram76
private theorem box5620_15_gram74_checked : box5620_15_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram74_run box5620_15_gram74_left_eq box5620_15_gram74_right_eq box5620_15_gram75_checked box5620_15_gram76_checked

def box5620_15_gram68 : Tree 12 := .split 3 0xa193a3973296 7 9 (-153504330869491) box5620_15_gram69 box5620_15_gram74
private theorem box5620_15_gram68_checked : box5620_15_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram68_run box5620_15_gram68_left_eq box5620_15_gram68_right_eq box5620_15_gram69_checked box5620_15_gram74_checked

def box5620_15_gram56 : Tree 12 := .split 0 0x0 3 9 (-150257105227325) box5620_15_gram57 box5620_15_gram68
private theorem box5620_15_gram56_checked : box5620_15_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram56_run box5620_15_gram56_left_eq box5620_15_gram56_right_eq box5620_15_gram57_checked box5620_15_gram68_checked

private def box5620_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram55_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_15_gram79_run0 : Option (Grid 12) := box5620_15_gram79_run0Rows.map Grid.ofRows
private theorem box5620_15_gram79_run0_eq : (box5620_15_gram55_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_15_gram79_run0 := by decide +kernel

private theorem box5620_15_gram79_run : box5620_15_gram55_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_15_gram79_run0 :=
  box5620_15_gram79_run0_eq

private def box5620_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram79_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram79_left : Option (Grid 12) := box5620_15_gram79_leftRows.map Grid.ofRows
private theorem box5620_15_gram79_left_eq : splitChild? row5620Orientation.signs box5620_15_gram79_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram79_left := by decide +kernel

private def box5620_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram79_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram79_right : Option (Grid 12) := box5620_15_gram79_rightRows.map Grid.ofRows
private theorem box5620_15_gram79_right_eq : splitChild? row5620Orientation.signs box5620_15_gram79_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram79_right := by decide +kernel

private def box5620_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram79_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram80_run0 : Option (Grid 12) := box5620_15_gram80_run0Rows.map Grid.ofRows
private theorem box5620_15_gram80_run0_eq : (box5620_15_gram79_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram80_run0 := by decide +kernel

private theorem box5620_15_gram80_run : box5620_15_gram79_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram80_run0 :=
  box5620_15_gram80_run0_eq

def box5620_15_gram80 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram80_checked : box5620_15_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram80_run (by decide +kernel)

private def box5620_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram79_right.bind (run row5620Orientation.signs 8 0x321021303210803121303210a19342902130a39732969063))).map Grid.toRows)
private def box5620_15_gram81_run0 : Option (Grid 12) := box5620_15_gram81_run0Rows.map Grid.ofRows
private theorem box5620_15_gram81_run0_eq : (box5620_15_gram79_right.bind (run row5620Orientation.signs 8 0x321021303210803121303210a19342902130a39732969063)) = box5620_15_gram81_run0 := by decide +kernel

private def box5620_15_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram81_run0.bind (run row5620Orientation.signs 4 0x3210213032108031))).map Grid.toRows)
private def box5620_15_gram81_run8 : Option (Grid 12) := box5620_15_gram81_run8Rows.map Grid.ofRows
private theorem box5620_15_gram81_run8_eq : (box5620_15_gram81_run0.bind (run row5620Orientation.signs 4 0x3210213032108031)) = box5620_15_gram81_run8 := by decide +kernel

private theorem box5620_15_gram81_run : box5620_15_gram79_right.bind (run row5620Orientation.signs 12 0x321021303210803121303210a19342902130a39732969063) = box5620_15_gram81_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x321021303210803121303210a19342902130a39732969063 box5620_15_gram81_run0_eq (box5620_15_gram81_run8_eq)

private def box5620_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram81_run8 0 0 7 9 (-153504330869491) false).map Grid.toRows)
private def box5620_15_gram81_left : Option (Grid 12) := box5620_15_gram81_leftRows.map Grid.ofRows
private theorem box5620_15_gram81_left_eq : splitChild? row5620Orientation.signs box5620_15_gram81_run8 0 0 7 9 (-153504330869491) false = box5620_15_gram81_left := by decide +kernel

private def box5620_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram81_run8 0 0 7 9 (-153504330869491) true).map Grid.toRows)
private def box5620_15_gram81_right : Option (Grid 12) := box5620_15_gram81_rightRows.map Grid.ofRows
private theorem box5620_15_gram81_right_eq : splitChild? row5620Orientation.signs box5620_15_gram81_run8 0 0 7 9 (-153504330869491) true = box5620_15_gram81_right := by decide +kernel

private def box5620_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram81_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_15_gram82_run0 : Option (Grid 12) := box5620_15_gram82_run0Rows.map Grid.ofRows
private theorem box5620_15_gram82_run0_eq : (box5620_15_gram81_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_15_gram82_run0 := by decide +kernel

private theorem box5620_15_gram82_run : box5620_15_gram81_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_15_gram82_run0 :=
  box5620_15_gram82_run0_eq

private def box5620_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram82_run0 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram82_left : Option (Grid 12) := box5620_15_gram82_leftRows.map Grid.ofRows
private theorem box5620_15_gram82_left_eq : splitChild? row5620Orientation.signs box5620_15_gram82_run0 0 0 1 9 (59783816569271) false = box5620_15_gram82_left := by decide +kernel

private def box5620_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram82_run0 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram82_right : Option (Grid 12) := box5620_15_gram82_rightRows.map Grid.ofRows
private theorem box5620_15_gram82_right_eq : splitChild? row5620Orientation.signs box5620_15_gram82_run0 0 0 1 9 (59783816569271) true = box5620_15_gram82_right := by decide +kernel

private theorem box5620_15_gram83_run : box5620_15_gram82_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram82_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram82_left

private def box5620_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram82_left 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram83_left : Option (Grid 12) := box5620_15_gram83_leftRows.map Grid.ofRows
private theorem box5620_15_gram83_left_eq : splitChild? row5620Orientation.signs box5620_15_gram82_left 0 0 3 9 (-140350146490306) false = box5620_15_gram83_left := by decide +kernel

private def box5620_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram82_left 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram83_right : Option (Grid 12) := box5620_15_gram83_rightRows.map Grid.ofRows
private theorem box5620_15_gram83_right_eq : splitChild? row5620Orientation.signs box5620_15_gram82_left 0 0 3 9 (-140350146490306) true = box5620_15_gram83_right := by decide +kernel

private def box5620_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram83_left.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693a293a193719360939063984343919031))).map Grid.toRows)
private def box5620_15_gram84_run0 : Option (Grid 12) := box5620_15_gram84_run0Rows.map Grid.ofRows
private theorem box5620_15_gram84_run0_eq : (box5620_15_gram83_left.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693a293a193719360939063984343919031)) = box5620_15_gram84_run0 := by decide +kernel

private def box5620_15_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram84_run0.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693))).map Grid.toRows)
private def box5620_15_gram84_run8 : Option (Grid 12) := box5620_15_gram84_run8Rows.map Grid.ofRows
private theorem box5620_15_gram84_run8_eq : (box5620_15_gram84_run0.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693)) = box5620_15_gram84_run8 := by decide +kernel

private def box5620_15_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram84_run8.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a2806250628291))).map Grid.toRows)
private def box5620_15_gram84_run16 : Option (Grid 12) := box5620_15_gram84_run16Rows.map Grid.ofRows
private theorem box5620_15_gram84_run16_eq : (box5620_15_gram84_run8.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a2806250628291)) = box5620_15_gram84_run16 := by decide +kernel

private def box5620_15_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram84_run16.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a295))).map Grid.toRows)
private def box5620_15_gram84_run24 : Option (Grid 12) := box5620_15_gram84_run24Rows.map Grid.ofRows
private theorem box5620_15_gram84_run24_eq : (box5620_15_gram84_run16.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a295)) = box5620_15_gram84_run24 := by decide +kernel

private def box5620_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram84_run24.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a29581947293))).map Grid.toRows)
private def box5620_15_gram84_run32 : Option (Grid 12) := box5620_15_gram84_run32Rows.map Grid.ofRows
private theorem box5620_15_gram84_run32_eq : (box5620_15_gram84_run24.bind (run row5620Orientation.signs 8 0x7632328182308130213072a932a9839692a5a29581947293)) = box5620_15_gram84_run32 := by decide +kernel

private def box5620_15_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram84_run32.bind (run row5620Orientation.signs 4 0x7632328182308130))).map Grid.toRows)
private def box5620_15_gram84_run40 : Option (Grid 12) := box5620_15_gram84_run40Rows.map Grid.ofRows
private theorem box5620_15_gram84_run40_eq : (box5620_15_gram84_run32.bind (run row5620Orientation.signs 4 0x7632328182308130)) = box5620_15_gram84_run40 := by decide +kernel

private theorem box5620_15_gram84_run : box5620_15_gram83_left.bind (run row5620Orientation.signs 44 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693a293a193719360939063984343919031) = box5620_15_gram84_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693a293a193719360939063984343919031 box5620_15_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693 box5620_15_gram84_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a2806250628291 box5620_15_gram84_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a295 box5620_15_gram84_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x7632328182308130213072a932a9839692a5a29581947293 box5620_15_gram84_run32_eq (box5620_15_gram84_run40_eq)))))

def box5620_15_gram84 : Tree 12 := .close 44 0x7632328182308130213072a932a9839692a5a2958194729395a2a2919841952151a08130a176a29561737163a063804395a28062506282914091219051a9a697a397839681947693a293a193719360939063984343919031
private theorem box5620_15_gram84_checked : box5620_15_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram84_run (by decide +kernel)

private def box5620_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram83_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062a13260322130a697a39732967693a293))).map Grid.toRows)
private def box5620_15_gram85_run0 : Option (Grid 12) := box5620_15_gram85_run0Rows.map Grid.ofRows
private theorem box5620_15_gram85_run0_eq : (box5620_15_gram83_right.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062a13260322130a697a39732967693a293)) = box5620_15_gram85_run0 := by decide +kernel

private def box5620_15_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram85_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062))).map Grid.toRows)
private def box5620_15_gram85_run8 : Option (Grid 12) := box5620_15_gram85_run8Rows.map Grid.ofRows
private theorem box5620_15_gram85_run8_eq : (box5620_15_gram85_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062)) = box5620_15_gram85_run8 := by decide +kernel

private def box5620_15_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram85_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132))).map Grid.toRows)
private def box5620_15_gram85_run16 : Option (Grid 12) := box5620_15_gram85_run16Rows.map Grid.ofRows
private theorem box5620_15_gram85_run16_eq : (box5620_15_gram85_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9329692a5a293a132)) = box5620_15_gram85_run16 := by decide +kernel

private def box5620_15_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram85_run16.bind (run row5620Orientation.signs 2 0x92a59521))).map Grid.toRows)
private def box5620_15_gram85_run24 : Option (Grid 12) := box5620_15_gram85_run24Rows.map Grid.ofRows
private theorem box5620_15_gram85_run24_eq : (box5620_15_gram85_run16.bind (run row5620Orientation.signs 2 0x92a59521)) = box5620_15_gram85_run24 := by decide +kernel

private theorem box5620_15_gram85_run : box5620_15_gram83_right.bind (run row5620Orientation.signs 26 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062a13260322130a697a39732967693a293) = box5620_15_gram85_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062a13260322130a697a39732967693a293 box5620_15_gram85_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062 box5620_15_gram85_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x92a5952121305120321051a9329692a5a293a132 box5620_15_gram85_run16_eq (box5620_15_gram85_run24_eq)))

def box5620_15_gram85 : Tree 12 := .close 26 0x92a5952121305120321051a9329692a5a293a132952121305120321051a9a17671635062a13260322130a697a39732967693a293
private theorem box5620_15_gram85_checked : box5620_15_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram85_run (by decide +kernel)

def box5620_15_gram83 : Tree 12 := .split 0 0x0 3 9 (-140350146490306) box5620_15_gram84 box5620_15_gram85
private theorem box5620_15_gram83_checked : box5620_15_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram83_run box5620_15_gram83_left_eq box5620_15_gram83_right_eq box5620_15_gram84_checked box5620_15_gram85_checked

private def box5620_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram82_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031))).map Grid.toRows)
private def box5620_15_gram86_run0 : Option (Grid 12) := box5620_15_gram86_run0Rows.map Grid.ofRows
private theorem box5620_15_gram86_run0_eq : (box5620_15_gram82_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031)) = box5620_15_gram86_run0 := by decide +kernel

private def box5620_15_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram86_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230))).map Grid.toRows)
private def box5620_15_gram86_run8 : Option (Grid 12) := box5620_15_gram86_run8Rows.map Grid.ofRows
private theorem box5620_15_gram86_run8_eq : (box5620_15_gram86_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230)) = box5620_15_gram86_run8 := by decide +kernel

private def box5620_15_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram86_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296))).map Grid.toRows)
private def box5620_15_gram86_run16 : Option (Grid 12) := box5620_15_gram86_run16Rows.map Grid.ofRows
private theorem box5620_15_gram86_run16_eq : (box5620_15_gram86_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296)) = box5620_15_gram86_run16 := by decide +kernel

private def box5620_15_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram86_run16.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_15_gram86_run24 : Option (Grid 12) := box5620_15_gram86_run24Rows.map Grid.ofRows
private theorem box5620_15_gram86_run24_eq : (box5620_15_gram86_run16.bind (run row5620Orientation.signs 1 0x3120)) = box5620_15_gram86_run24 := by decide +kernel

private theorem box5620_15_gram86_run : box5620_15_gram82_right.bind (run row5620Orientation.signs 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031) = box5620_15_gram86_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031 box5620_15_gram86_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984181308396329692868294428380628291429198414230 box5620_15_gram86_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841813083963296 box5620_15_gram86_run16_eq (box5620_15_gram86_run24_eq)))

def box5620_15_gram86 : Tree 12 := .close 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031
private theorem box5620_15_gram86_checked : box5620_15_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram86_run (by decide +kernel)

def box5620_15_gram82 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 1 9 (59783816569271) box5620_15_gram83 box5620_15_gram86
private theorem box5620_15_gram82_checked : box5620_15_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram82_run box5620_15_gram82_left_eq box5620_15_gram82_right_eq box5620_15_gram83_checked box5620_15_gram86_checked

private def box5620_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram81_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_15_gram87_run0 : Option (Grid 12) := box5620_15_gram87_run0Rows.map Grid.ofRows
private theorem box5620_15_gram87_run0_eq : (box5620_15_gram81_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_15_gram87_run0 := by decide +kernel

private theorem box5620_15_gram87_run : box5620_15_gram81_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_15_gram87_run0 :=
  box5620_15_gram87_run0_eq

private def box5620_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram87_run0 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram87_left : Option (Grid 12) := box5620_15_gram87_leftRows.map Grid.ofRows
private theorem box5620_15_gram87_left_eq : splitChild? row5620Orientation.signs box5620_15_gram87_run0 0 0 1 9 (59783816569271) false = box5620_15_gram87_left := by decide +kernel

private def box5620_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram87_run0 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram87_right : Option (Grid 12) := box5620_15_gram87_rightRows.map Grid.ofRows
private theorem box5620_15_gram87_right_eq : splitChild? row5620Orientation.signs box5620_15_gram87_run0 0 0 1 9 (59783816569271) true = box5620_15_gram87_right := by decide +kernel

private theorem box5620_15_gram88_run : box5620_15_gram87_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram87_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram87_left

private def box5620_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram87_left 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram88_left : Option (Grid 12) := box5620_15_gram88_leftRows.map Grid.ofRows
private theorem box5620_15_gram88_left_eq : splitChild? row5620Orientation.signs box5620_15_gram87_left 0 0 3 9 (-140350146490306) false = box5620_15_gram88_left := by decide +kernel

private def box5620_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram87_left 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram88_right : Option (Grid 12) := box5620_15_gram88_rightRows.map Grid.ofRows
private theorem box5620_15_gram88_right_eq : splitChild? row5620Orientation.signs box5620_15_gram87_left 0 0 3 9 (-140350146490306) true = box5620_15_gram88_right := by decide +kernel

private def box5620_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram88_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697a3977693a293a1936193609390639031))).map Grid.toRows)
private def box5620_15_gram89_run0 : Option (Grid 12) := box5620_15_gram89_run0Rows.map Grid.ofRows
private theorem box5620_15_gram89_run0_eq : (box5620_15_gram88_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697a3977693a293a1936193609390639031)) = box5620_15_gram89_run0 := by decide +kernel

private def box5620_15_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram89_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697))).map Grid.toRows)
private def box5620_15_gram89_run8 : Option (Grid 12) := box5620_15_gram89_run8Rows.map Grid.ofRows
private theorem box5620_15_gram89_run8_eq : (box5620_15_gram89_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697)) = box5620_15_gram89_run8 := by decide +kernel

private def box5620_15_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram89_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295))).map Grid.toRows)
private def box5620_15_gram89_run16 : Option (Grid 12) := box5620_15_gram89_run16Rows.map Grid.ofRows
private theorem box5620_15_gram89_run16_eq : (box5620_15_gram89_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952151a03210a176a295)) = box5620_15_gram89_run16 := by decide +kernel

private def box5620_15_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram89_run16.bind (run row5620Orientation.signs 3 0x72a992a5a295))).map Grid.toRows)
private def box5620_15_gram89_run24 : Option (Grid 12) := box5620_15_gram89_run24Rows.map Grid.ofRows
private theorem box5620_15_gram89_run24_eq : (box5620_15_gram89_run16.bind (run row5620Orientation.signs 3 0x72a992a5a295)) = box5620_15_gram89_run24 := by decide +kernel

private theorem box5620_15_gram89_run : box5620_15_gram88_left.bind (run row5620Orientation.signs 27 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697a3977693a293a1936193609390639031) = box5620_15_gram89_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697a3977693a293a1936193609390639031 box5620_15_gram89_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697 box5620_15_gram89_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x72a992a5a295729395a2a291952151a03210a176a295 box5620_15_gram89_run16_eq (box5620_15_gram89_run24_eq)))

def box5620_15_gram89 : Tree 12 := .close 27 0x72a992a5a295729395a2a291952151a03210a176a295a6937163a06395a25062219051a9a697a3977693a293a1936193609390639031
private theorem box5620_15_gram89_checked : box5620_15_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram89_run (by decide +kernel)

private def box5620_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram88_right.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a16395a2506260322130a3973296a693a293))).map Grid.toRows)
private def box5620_15_gram90_run0 : Option (Grid 12) := box5620_15_gram90_run0Rows.map Grid.ofRows
private theorem box5620_15_gram90_run0_eq : (box5620_15_gram88_right.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a16395a2506260322130a3973296a693a293)) = box5620_15_gram90_run0 := by decide +kernel

private def box5620_15_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram90_run0.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a163))).map Grid.toRows)
private def box5620_15_gram90_run8 : Option (Grid 12) := box5620_15_gram90_run8Rows.map Grid.ofRows
private theorem box5620_15_gram90_run8_eq : (box5620_15_gram90_run0.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a163)) = box5620_15_gram90_run8 := by decide +kernel

private def box5620_15_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram90_run8.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9))).map Grid.toRows)
private def box5620_15_gram90_run16 : Option (Grid 12) := box5620_15_gram90_run16Rows.map Grid.ofRows
private theorem box5620_15_gram90_run16_eq : (box5620_15_gram90_run8.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9)) = box5620_15_gram90_run16 := by decide +kernel

private def box5620_15_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram90_run16.bind (run row5620Orientation.signs 7 0x92a5a29395212130512051a93296))).map Grid.toRows)
private def box5620_15_gram90_run24 : Option (Grid 12) := box5620_15_gram90_run24Rows.map Grid.ofRows
private theorem box5620_15_gram90_run24_eq : (box5620_15_gram90_run16.bind (run row5620Orientation.signs 7 0x92a5a29395212130512051a93296)) = box5620_15_gram90_run24 := by decide +kernel

private theorem box5620_15_gram90_run : box5620_15_gram88_right.bind (run row5620Orientation.signs 31 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a16395a2506260322130a3973296a693a293) = box5620_15_gram90_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a16395a2506260322130a3973296a693a293 box5620_15_gram90_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a163 box5620_15_gram90_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9 box5620_15_gram90_run16_eq (box5620_15_gram90_run24_eq)))

def box5620_15_gram90 : Tree 12 := .close 31 0x92a5a29395212130512051a9329692a5a293a132952121305120321051a9a29595a2a13221303210a295a293a16395a2506260322130a3973296a693a293
private theorem box5620_15_gram90_checked : box5620_15_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram90_run (by decide +kernel)

def box5620_15_gram88 : Tree 12 := .split 0 0x0 3 9 (-140350146490306) box5620_15_gram89 box5620_15_gram90
private theorem box5620_15_gram88_checked : box5620_15_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram88_run box5620_15_gram88_left_eq box5620_15_gram88_right_eq box5620_15_gram89_checked box5620_15_gram90_checked

private def box5620_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram87_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031))).map Grid.toRows)
private def box5620_15_gram91_run0 : Option (Grid 12) := box5620_15_gram91_run0Rows.map Grid.ofRows
private theorem box5620_15_gram91_run0_eq : (box5620_15_gram87_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031)) = box5620_15_gram91_run0 := by decide +kernel

private def box5620_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram91_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230))).map Grid.toRows)
private def box5620_15_gram91_run8 : Option (Grid 12) := box5620_15_gram91_run8Rows.map Grid.ofRows
private theorem box5620_15_gram91_run8_eq : (box5620_15_gram91_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230)) = box5620_15_gram91_run8 := by decide +kernel

private def box5620_15_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram91_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296))).map Grid.toRows)
private def box5620_15_gram91_run16 : Option (Grid 12) := box5620_15_gram91_run16Rows.map Grid.ofRows
private theorem box5620_15_gram91_run16_eq : (box5620_15_gram91_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296)) = box5620_15_gram91_run16 := by decide +kernel

private def box5620_15_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram91_run16.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_15_gram91_run24 : Option (Grid 12) := box5620_15_gram91_run24Rows.map Grid.ofRows
private theorem box5620_15_gram91_run24_eq : (box5620_15_gram91_run16.bind (run row5620Orientation.signs 1 0x3120)) = box5620_15_gram91_run24 := by decide +kernel

private theorem box5620_15_gram91_run : box5620_15_gram87_right.bind (run row5620Orientation.signs 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031) = box5620_15_gram91_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031 box5620_15_gram91_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984181308396329692868294428380628291429198414230 box5620_15_gram91_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841813083963296 box5620_15_gram91_run16_eq (box5620_15_gram91_run24_eq)))

def box5620_15_gram91 : Tree 12 := .close 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031
private theorem box5620_15_gram91_checked : box5620_15_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram91_run (by decide +kernel)

def box5620_15_gram87 : Tree 12 := .split 1 0xa397 1 9 (59783816569271) box5620_15_gram88 box5620_15_gram91
private theorem box5620_15_gram87_checked : box5620_15_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram87_run box5620_15_gram87_left_eq box5620_15_gram87_right_eq box5620_15_gram88_checked box5620_15_gram91_checked

def box5620_15_gram81 : Tree 12 := .split 12 0x321021303210803121303210a19342902130a39732969063 7 9 (-153504330869491) box5620_15_gram82 box5620_15_gram87
private theorem box5620_15_gram81_checked : box5620_15_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram79_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram81_run box5620_15_gram81_left_eq box5620_15_gram81_right_eq box5620_15_gram82_checked box5620_15_gram87_checked

def box5620_15_gram79 : Tree 12 := .split 3 0x403181944391 3 9 (-150257105227325) box5620_15_gram80 box5620_15_gram81
private theorem box5620_15_gram79_checked : box5620_15_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram79_run box5620_15_gram79_left_eq box5620_15_gram79_right_eq box5620_15_gram80_checked box5620_15_gram81_checked

def box5620_15_gram55 : Tree 12 := .split 0 0x0 1 9 (49814668364048) box5620_15_gram56 box5620_15_gram79
theorem box5620_15_gram55_checked : box5620_15_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram55_run box5620_15_gram55_left_eq box5620_15_gram55_right_eq box5620_15_gram56_checked box5620_15_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

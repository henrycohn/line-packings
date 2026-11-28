module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_14_gram49_run : box5620_14_gram48_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram48_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram48_left

private def box5620_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_left 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5620_14_gram49_left : Option (Grid 12) := box5620_14_gram49_leftRows.map Grid.ofRows
private theorem box5620_14_gram49_left_eq : splitChild? row5620Orientation.signs box5620_14_gram48_left 0 0 1 9 (48900859468590) false = box5620_14_gram49_left := by decide +kernel

private def box5620_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram48_left 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5620_14_gram49_right : Option (Grid 12) := box5620_14_gram49_rightRows.map Grid.ofRows
private theorem box5620_14_gram49_right_eq : splitChild? row5620Orientation.signs box5620_14_gram48_left 0 0 1 9 (48900859468590) true = box5620_14_gram49_right := by decide +kernel

private theorem box5620_14_gram50_run : box5620_14_gram49_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram49_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram49_left

private def box5620_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram49_left 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram50_left : Option (Grid 12) := box5620_14_gram50_leftRows.map Grid.ofRows
private theorem box5620_14_gram50_left_eq : splitChild? row5620Orientation.signs box5620_14_gram49_left 0 0 3 9 (-149939572190111) false = box5620_14_gram50_left := by decide +kernel

private def box5620_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram49_left 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram50_right : Option (Grid 12) := box5620_14_gram50_rightRows.map Grid.ofRows
private theorem box5620_14_gram50_right_eq : splitChild? row5620Orientation.signs box5620_14_gram49_left 0 0 3 9 (-149939572190111) true = box5620_14_gram50_right := by decide +kernel

private def box5620_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram50_left.bind (run row5620Orientation.signs 4 0x7163769390639031))).map Grid.toRows)
private def box5620_14_gram51_run0 : Option (Grid 12) := box5620_14_gram51_run0Rows.map Grid.ofRows
private theorem box5620_14_gram51_run0_eq : (box5620_14_gram50_left.bind (run row5620Orientation.signs 4 0x7163769390639031)) = box5620_14_gram51_run0 := by decide +kernel

private theorem box5620_14_gram51_run : box5620_14_gram50_left.bind (run row5620Orientation.signs 4 0x7163769390639031) = box5620_14_gram51_run0 :=
  box5620_14_gram51_run0_eq

private def box5620_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram51_run0 0 0 7 9 (-152907215653820) false).map Grid.toRows)
private def box5620_14_gram51_left : Option (Grid 12) := box5620_14_gram51_leftRows.map Grid.ofRows
private theorem box5620_14_gram51_left_eq : splitChild? row5620Orientation.signs box5620_14_gram51_run0 0 0 7 9 (-152907215653820) false = box5620_14_gram51_left := by decide +kernel

private def box5620_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram51_run0 0 0 7 9 (-152907215653820) true).map Grid.toRows)
private def box5620_14_gram51_right : Option (Grid 12) := box5620_14_gram51_rightRows.map Grid.ofRows
private theorem box5620_14_gram51_right_eq : splitChild? row5620Orientation.signs box5620_14_gram51_run0 0 0 7 9 (-152907215653820) true = box5620_14_gram51_right := by decide +kernel

private def box5620_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram51_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397))).map Grid.toRows)
private def box5620_14_gram52_run0 : Option (Grid 12) := box5620_14_gram52_run0Rows.map Grid.ofRows
private theorem box5620_14_gram52_run0_eq : (box5620_14_gram51_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397)) = box5620_14_gram52_run0 := by decide +kernel

private theorem box5620_14_gram52_run : box5620_14_gram51_left.bind (run row5620Orientation.signs 4 0xa176a193a697a397) = box5620_14_gram52_run0 :=
  box5620_14_gram52_run0_eq

private def box5620_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram52_run0 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram52_left : Option (Grid 12) := box5620_14_gram52_leftRows.map Grid.ofRows
private theorem box5620_14_gram52_left_eq : splitChild? row5620Orientation.signs box5620_14_gram52_run0 0 0 1 9 (38839610863650) false = box5620_14_gram52_left := by decide +kernel

private def box5620_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram52_run0 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram52_right : Option (Grid 12) := box5620_14_gram52_rightRows.map Grid.ofRows
private theorem box5620_14_gram52_right_eq : splitChild? row5620Orientation.signs box5620_14_gram52_run0 0 0 1 9 (38839610863650) true = box5620_14_gram52_right := by decide +kernel

private def box5620_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram52_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190))).map Grid.toRows)
private def box5620_14_gram53_run0 : Option (Grid 12) := box5620_14_gram53_run0Rows.map Grid.ofRows
private theorem box5620_14_gram53_run0_eq : (box5620_14_gram52_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190)) = box5620_14_gram53_run0 := by decide +kernel

private def box5620_14_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram53_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a2919261))).map Grid.toRows)
private def box5620_14_gram53_run8 : Option (Grid 12) := box5620_14_gram53_run8Rows.map Grid.ofRows
private theorem box5620_14_gram53_run8_eq : (box5620_14_gram53_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a2919261)) = box5620_14_gram53_run8 := by decide +kernel

private def box5620_14_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram53_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120))).map Grid.toRows)
private def box5620_14_gram53_run16 : Option (Grid 12) := box5620_14_gram53_run16Rows.map Grid.ofRows
private theorem box5620_14_gram53_run16_eq : (box5620_14_gram53_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260329261952121905120)) = box5620_14_gram53_run16 := by decide +kernel

private def box5620_14_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram53_run16.bind (run row5620Orientation.signs 4 0x92a5a29195215120))).map Grid.toRows)
private def box5620_14_gram53_run24 : Option (Grid 12) := box5620_14_gram53_run24Rows.map Grid.ofRows
private theorem box5620_14_gram53_run24_eq : (box5620_14_gram53_run16.bind (run row5620Orientation.signs 4 0x92a5a29195215120)) = box5620_14_gram53_run24 := by decide +kernel

private theorem box5620_14_gram53_run : box5620_14_gram52_left.bind (run row5620Orientation.signs 28 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190) = box5620_14_gram53_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190 box5620_14_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a2919261 box5620_14_gram53_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a2919521512051a95062a13260329261952121905120 box5620_14_gram53_run16_eq (box5620_14_gram53_run24_eq)))

def box5620_14_gram53 : Tree 12 := .close 28 0x92a5a2919521512051a95062a13260329261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190
private theorem box5620_14_gram53_checked : box5620_14_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram53_run (by decide +kernel)

private def box5620_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram52_right.bind (run row5620Orientation.signs 4 0x6592926121909031))).map Grid.toRows)
private def box5620_14_gram54_run0 : Option (Grid 12) := box5620_14_gram54_run0Rows.map Grid.ofRows
private theorem box5620_14_gram54_run0_eq : (box5620_14_gram52_right.bind (run row5620Orientation.signs 4 0x6592926121909031)) = box5620_14_gram54_run0 := by decide +kernel

private theorem box5620_14_gram54_run : box5620_14_gram52_right.bind (run row5620Orientation.signs 4 0x6592926121909031) = box5620_14_gram54_run0 :=
  box5620_14_gram54_run0_eq

private def box5620_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram54_run0 0 0 3 9 (-159837880448844) false).map Grid.toRows)
private def box5620_14_gram54_left : Option (Grid 12) := box5620_14_gram54_leftRows.map Grid.ofRows
private theorem box5620_14_gram54_left_eq : splitChild? row5620Orientation.signs box5620_14_gram54_run0 0 0 3 9 (-159837880448844) false = box5620_14_gram54_left := by decide +kernel

private def box5620_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram54_run0 0 0 3 9 (-159837880448844) true).map Grid.toRows)
private def box5620_14_gram54_right : Option (Grid 12) := box5620_14_gram54_rightRows.map Grid.ofRows
private theorem box5620_14_gram54_right_eq : splitChild? row5620Orientation.signs box5620_14_gram54_run0 0 0 3 9 (-159837880448844) true = box5620_14_gram54_right := by decide +kernel

private def box5620_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram54_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram55_run0 : Option (Grid 12) := box5620_14_gram55_run0Rows.map Grid.ofRows
private theorem box5620_14_gram55_run0_eq : (box5620_14_gram54_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram55_run0 := by decide +kernel

private theorem box5620_14_gram55_run : box5620_14_gram54_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram55_run0 :=
  box5620_14_gram55_run0_eq

def box5620_14_gram55 : Tree 12 := .close 1 0x9031
private theorem box5620_14_gram55_checked : box5620_14_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram55_run (by decide +kernel)

private def box5620_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram54_right.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697a397a176a6937693a193619360939063))).map Grid.toRows)
private def box5620_14_gram56_run0 : Option (Grid 12) := box5620_14_gram56_run0Rows.map Grid.ofRows
private theorem box5620_14_gram56_run0_eq : (box5620_14_gram54_right.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697a397a176a6937693a193619360939063)) = box5620_14_gram56_run0 := by decide +kernel

private def box5620_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram56_run0.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697))).map Grid.toRows)
private def box5620_14_gram56_run8 : Option (Grid 12) := box5620_14_gram56_run8Rows.map Grid.ofRows
private theorem box5620_14_gram56_run8_eq : (box5620_14_gram56_run0.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697)) = box5620_14_gram56_run8 := by decide +kernel

private def box5620_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram56_run8.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a193))).map Grid.toRows)
private def box5620_14_gram56_run16 : Option (Grid 12) := box5620_14_gram56_run16Rows.map Grid.ofRows
private theorem box5620_14_gram56_run16_eq : (box5620_14_gram56_run8.bind (run row5620Orientation.signs 8 0x90a5506250919521652151a0219051a9a176a193)) = box5620_14_gram56_run16 := by decide +kernel

private def box5620_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram56_run16.bind (run row5620Orientation.signs 2 0x90a55062))).map Grid.toRows)
private def box5620_14_gram56_run24 : Option (Grid 12) := box5620_14_gram56_run24Rows.map Grid.ofRows
private theorem box5620_14_gram56_run24_eq : (box5620_14_gram56_run16.bind (run row5620Orientation.signs 2 0x90a55062)) = box5620_14_gram56_run24 := by decide +kernel

private theorem box5620_14_gram56_run : box5620_14_gram54_right.bind (run row5620Orientation.signs 26 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697a397a176a6937693a193619360939063) = box5620_14_gram56_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697a397a176a6937693a193619360939063 box5620_14_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697 box5620_14_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x90a5506250919521652151a0219051a9a176a193 box5620_14_gram56_run16_eq (box5620_14_gram56_run24_eq)))

def box5620_14_gram56 : Tree 12 := .close 26 0x90a5506250919521652151a0219051a9a176a1937163a06395a25062a29192612190a697a397a176a6937693a193619360939063
private theorem box5620_14_gram56_checked : box5620_14_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram56_run (by decide +kernel)

def box5620_14_gram54 : Tree 12 := .split 4 0x6592926121909031 3 9 (-159837880448844) box5620_14_gram55 box5620_14_gram56
private theorem box5620_14_gram54_checked : box5620_14_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram54_run box5620_14_gram54_left_eq box5620_14_gram54_right_eq box5620_14_gram55_checked box5620_14_gram56_checked

def box5620_14_gram52 : Tree 12 := .split 4 0xa176a193a697a397 1 9 (38839610863650) box5620_14_gram53 box5620_14_gram54
private theorem box5620_14_gram52_checked : box5620_14_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram52_run box5620_14_gram52_left_eq box5620_14_gram52_right_eq box5620_14_gram53_checked box5620_14_gram54_checked

private def box5620_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram51_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693))).map Grid.toRows)
private def box5620_14_gram57_run0 : Option (Grid 12) := box5620_14_gram57_run0Rows.map Grid.ofRows
private theorem box5620_14_gram57_run0_eq : (box5620_14_gram51_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693)) = box5620_14_gram57_run0 := by decide +kernel

private theorem box5620_14_gram57_run : box5620_14_gram51_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693) = box5620_14_gram57_run0 :=
  box5620_14_gram57_run0_eq

private def box5620_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram57_run0 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram57_left : Option (Grid 12) := box5620_14_gram57_leftRows.map Grid.ofRows
private theorem box5620_14_gram57_left_eq : splitChild? row5620Orientation.signs box5620_14_gram57_run0 0 0 1 9 (38839610863650) false = box5620_14_gram57_left := by decide +kernel

private def box5620_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram57_run0 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram57_right : Option (Grid 12) := box5620_14_gram57_rightRows.map Grid.ofRows
private theorem box5620_14_gram57_right_eq : splitChild? row5620Orientation.signs box5620_14_gram57_run0 0 0 1 9 (38839610863650) true = box5620_14_gram57_right := by decide +kernel

private def box5620_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram57_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a291926132619041403121903210a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_14_gram58_run0 : Option (Grid 12) := box5620_14_gram58_run0Rows.map Grid.ofRows
private theorem box5620_14_gram58_run0_eq : (box5620_14_gram57_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a291926132619041403121903210a29595a24391a291926190312190)) = box5620_14_gram58_run0 := by decide +kernel

private def box5620_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram58_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a29192613261904140312190))).map Grid.toRows)
private def box5620_14_gram58_run8 : Option (Grid 12) := box5620_14_gram58_run8Rows.map Grid.ofRows
private theorem box5620_14_gram58_run8_eq : (box5620_14_gram58_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a29192613261904140312190)) = box5620_14_gram58_run8 := by decide +kernel

private def box5620_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram58_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062))).map Grid.toRows)
private def box5620_14_gram58_run16 : Option (Grid 12) := box5620_14_gram58_run16Rows.map Grid.ofRows
private theorem box5620_14_gram58_run16_eq : (box5620_14_gram58_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062)) = box5620_14_gram58_run16 := by decide +kernel

private def box5620_14_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram58_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032))).map Grid.toRows)
private def box5620_14_gram58_run24 : Option (Grid 12) := box5620_14_gram58_run24Rows.map Grid.ofRows
private theorem box5620_14_gram58_run24_eq : (box5620_14_gram58_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032)) = box5620_14_gram58_run24 := by decide +kernel

private theorem box5620_14_gram58_run : box5620_14_gram57_left.bind (run row5620Orientation.signs 32 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a291926132619041403121903210a29595a24391a291926190312190) = box5620_14_gram58_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a291926132619041403121903210a29595a24391a291926190312190 box5620_14_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a29192613261904140312190 box5620_14_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062 box5620_14_gram58_run16_eq (box5620_14_gram58_run24_eq)))

def box5620_14_gram58 : Tree 12 := .close 32 0x92a5a2919521512051a95062a1326032952121905120321051a9a29595a25062a1326032a291926132619041403121903210a29595a24391a291926190312190
private theorem box5620_14_gram58_checked : box5620_14_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram58_run (by decide +kernel)

private def box5620_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram57_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram59_run0 : Option (Grid 12) := box5620_14_gram59_run0Rows.map Grid.ofRows
private theorem box5620_14_gram59_run0_eq : (box5620_14_gram57_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram59_run0 := by decide +kernel

private theorem box5620_14_gram59_run : box5620_14_gram57_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram59_run0 :=
  box5620_14_gram59_run0_eq

private def box5620_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram59_run0 0 0 3 9 (-159837880448844) false).map Grid.toRows)
private def box5620_14_gram59_left : Option (Grid 12) := box5620_14_gram59_leftRows.map Grid.ofRows
private theorem box5620_14_gram59_left_eq : splitChild? row5620Orientation.signs box5620_14_gram59_run0 0 0 3 9 (-159837880448844) false = box5620_14_gram59_left := by decide +kernel

private def box5620_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram59_run0 0 0 3 9 (-159837880448844) true).map Grid.toRows)
private def box5620_14_gram59_right : Option (Grid 12) := box5620_14_gram59_rightRows.map Grid.ofRows
private theorem box5620_14_gram59_right_eq : splitChild? row5620Orientation.signs box5620_14_gram59_run0 0 0 3 9 (-159837880448844) true = box5620_14_gram59_right := by decide +kernel

private def box5620_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram59_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram60_run0 : Option (Grid 12) := box5620_14_gram60_run0Rows.map Grid.ofRows
private theorem box5620_14_gram60_run0_eq : (box5620_14_gram59_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram60_run0 := by decide +kernel

private theorem box5620_14_gram60_run : box5620_14_gram59_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram60_run0 :=
  box5620_14_gram60_run0_eq

def box5620_14_gram60 : Tree 12 := .close 1 0x9031
private theorem box5620_14_gram60_checked : box5620_14_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram60_run (by decide +kernel)

private def box5620_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram59_right.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697a397a176a69376937193619360939063))).map Grid.toRows)
private def box5620_14_gram61_run0 : Option (Grid 12) := box5620_14_gram61_run0Rows.map Grid.ofRows
private theorem box5620_14_gram61_run0_eq : (box5620_14_gram59_right.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697a397a176a69376937193619360939063)) = box5620_14_gram61_run0 := by decide +kernel

private def box5620_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram61_run0.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697))).map Grid.toRows)
private def box5620_14_gram61_run8 : Option (Grid 12) := box5620_14_gram61_run8Rows.map Grid.ofRows
private theorem box5620_14_gram61_run8_eq : (box5620_14_gram61_run0.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697)) = box5620_14_gram61_run8 := by decide +kernel

private def box5620_14_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram61_run8.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a193))).map Grid.toRows)
private def box5620_14_gram61_run16 : Option (Grid 12) := box5620_14_gram61_run16Rows.map Grid.ofRows
private theorem box5620_14_gram61_run16_eq : (box5620_14_gram61_run8.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a051a9a176a295a193)) = box5620_14_gram61_run16 := by decide +kernel

private def box5620_14_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram61_run16.bind (run row5620Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box5620_14_gram61_run24 : Option (Grid 12) := box5620_14_gram61_run24Rows.map Grid.ofRows
private theorem box5620_14_gram61_run24_eq : (box5620_14_gram61_run16.bind (run row5620Orientation.signs 1 0x90a5)) = box5620_14_gram61_run24 := by decide +kernel

private theorem box5620_14_gram61_run : box5620_14_gram59_right.bind (run row5620Orientation.signs 25 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697a397a176a69376937193619360939063) = box5620_14_gram61_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697a397a176a69376937193619360939063 box5620_14_gram61_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697 box5620_14_gram61_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x90a550a2a291952151a051a9a176a295a193 box5620_14_gram61_run16_eq (box5620_14_gram61_run24_eq)))

def box5620_14_gram61 : Tree 12 := .close 25 0x90a550a2a291952151a051a9a176a295a1937163a06395a25062a29192612190a697a397a176a69376937193619360939063
private theorem box5620_14_gram61_checked : box5620_14_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram61_run (by decide +kernel)

def box5620_14_gram59 : Tree 12 := .split 1 0x9031 3 9 (-159837880448844) box5620_14_gram60 box5620_14_gram61
private theorem box5620_14_gram59_checked : box5620_14_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram59_run box5620_14_gram59_left_eq box5620_14_gram59_right_eq box5620_14_gram60_checked box5620_14_gram61_checked

def box5620_14_gram57 : Tree 12 := .split 4 0xa1737163a3977693 1 9 (38839610863650) box5620_14_gram58 box5620_14_gram59
private theorem box5620_14_gram57_checked : box5620_14_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram57_run box5620_14_gram57_left_eq box5620_14_gram57_right_eq box5620_14_gram58_checked box5620_14_gram59_checked

def box5620_14_gram51 : Tree 12 := .split 4 0x7163769390639031 7 9 (-152907215653820) box5620_14_gram52 box5620_14_gram57
private theorem box5620_14_gram51_checked : box5620_14_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram51_run box5620_14_gram51_left_eq box5620_14_gram51_right_eq box5620_14_gram52_checked box5620_14_gram57_checked

private def box5620_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram50_right.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210213032103296a19392612130a3973296))).map Grid.toRows)
private def box5620_14_gram62_run0 : Option (Grid 12) := box5620_14_gram62_run0Rows.map Grid.ofRows
private theorem box5620_14_gram62_run0_eq : (box5620_14_gram50_right.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210213032103296a19392612130a3973296)) = box5620_14_gram62_run0 := by decide +kernel

private def box5620_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram62_run0.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210))).map Grid.toRows)
private def box5620_14_gram62_run8 : Option (Grid 12) := box5620_14_gram62_run8Rows.map Grid.ofRows
private theorem box5620_14_gram62_run8_eq : (box5620_14_gram62_run0.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210)) = box5620_14_gram62_run8 := by decide +kernel

private def box5620_14_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram62_run8.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a2))).map Grid.toRows)
private def box5620_14_gram62_run16 : Option (Grid 12) := box5620_14_gram62_run16Rows.map Grid.ofRows
private theorem box5620_14_gram62_run16_eq : (box5620_14_gram62_run8.bind (run row5620Orientation.signs 8 0x3296a295a29395a265929261213032103296a29595a2)) = box5620_14_gram62_run16 := by decide +kernel

private def box5620_14_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram62_run16.bind (run row5620Orientation.signs 3 0x3296a295a293))).map Grid.toRows)
private def box5620_14_gram62_run24 : Option (Grid 12) := box5620_14_gram62_run24Rows.map Grid.ofRows
private theorem box5620_14_gram62_run24_eq : (box5620_14_gram62_run16.bind (run row5620Orientation.signs 3 0x3296a295a293)) = box5620_14_gram62_run24 := by decide +kernel

private theorem box5620_14_gram62_run : box5620_14_gram50_right.bind (run row5620Orientation.signs 27 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210213032103296a19392612130a3973296) = box5620_14_gram62_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210213032103296a19392612130a3973296 box5620_14_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210 box5620_14_gram62_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x3296a295a29395a265929261213032103296a29595a2 box5620_14_gram62_run16_eq (box5620_14_gram62_run24_eq)))

private def box5620_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram62_run24 0 0 7 9 (-152907215653820) false).map Grid.toRows)
private def box5620_14_gram62_left : Option (Grid 12) := box5620_14_gram62_leftRows.map Grid.ofRows
private theorem box5620_14_gram62_left_eq : splitChild? row5620Orientation.signs box5620_14_gram62_run24 0 0 7 9 (-152907215653820) false = box5620_14_gram62_left := by decide +kernel

private def box5620_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram62_run24 0 0 7 9 (-152907215653820) true).map Grid.toRows)
private def box5620_14_gram62_right : Option (Grid 12) := box5620_14_gram62_rightRows.map Grid.ofRows
private theorem box5620_14_gram62_right_eq : splitChild? row5620Orientation.signs box5620_14_gram62_run24 0 0 7 9 (-152907215653820) true = box5620_14_gram62_right := by decide +kernel

private def box5620_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram62_left.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296a295769395a250626032926121303210))).map Grid.toRows)
private def box5620_14_gram63_run0 : Option (Grid 12) := box5620_14_gram63_run0Rows.map Grid.ofRows
private theorem box5620_14_gram63_run0_eq : (box5620_14_gram62_left.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296a295769395a250626032926121303210)) = box5620_14_gram63_run0 := by decide +kernel

private def box5620_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run0.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296))).map Grid.toRows)
private def box5620_14_gram63_run8 : Option (Grid 12) := box5620_14_gram63_run8Rows.map Grid.ofRows
private theorem box5620_14_gram63_run8_eq : (box5620_14_gram63_run0.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296)) = box5620_14_gram63_run8 := by decide +kernel

private def box5620_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run8.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293))).map Grid.toRows)
private def box5620_14_gram63_run16 : Option (Grid 12) := box5620_14_gram63_run16Rows.map Grid.ofRows
private theorem box5620_14_gram63_run16_eq : (box5620_14_gram63_run8.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293)) = box5620_14_gram63_run16 := by decide +kernel

private def box5620_14_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run16.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592))).map Grid.toRows)
private def box5620_14_gram63_run24 : Option (Grid 12) := box5620_14_gram63_run24Rows.map Grid.ofRows
private theorem box5620_14_gram63_run24_eq : (box5620_14_gram63_run16.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592)) = box5620_14_gram63_run24 := by decide +kernel

private def box5620_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run24.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9))).map Grid.toRows)
private def box5620_14_gram63_run32 : Option (Grid 12) := box5620_14_gram63_run32Rows.map Grid.ofRows
private theorem box5620_14_gram63_run32_eq : (box5620_14_gram63_run24.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9)) = box5620_14_gram63_run32 := by decide +kernel

private def box5620_14_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run32.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a9))).map Grid.toRows)
private def box5620_14_gram63_run40 : Option (Grid 12) := box5620_14_gram63_run40Rows.map Grid.ofRows
private theorem box5620_14_gram63_run40_eq : (box5620_14_gram63_run32.bind (run row5620Orientation.signs 8 0x219595a3516395a25362615295216521213053a9)) = box5620_14_gram63_run40 := by decide +kernel

private def box5620_14_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram63_run40.bind (run row5620Orientation.signs 2 0x219595a3))).map Grid.toRows)
private def box5620_14_gram63_run48 : Option (Grid 12) := box5620_14_gram63_run48Rows.map Grid.ofRows
private theorem box5620_14_gram63_run48_eq : (box5620_14_gram63_run40.bind (run row5620Orientation.signs 2 0x219595a3)) = box5620_14_gram63_run48 := by decide +kernel

private theorem box5620_14_gram63_run : box5620_14_gram62_left.bind (run row5620Orientation.signs 50 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296a295769395a250626032926121303210) = box5620_14_gram63_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296a295769395a250626032926121303210 box5620_14_gram63_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296 box5620_14_gram63_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293 box5620_14_gram63_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592 box5620_14_gram63_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9 box5620_14_gram63_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x219595a3516395a25362615295216521213053a9 box5620_14_gram63_run40_eq (box5620_14_gram63_run48_eq))))))

def box5620_14_gram63 : Tree 12 := .close 50 0x219595a3516395a25362615295216521213053a951a9329692a595a2a1529521512051a9a2955062a132952151a9a29595a26592a132603295215120321051a9a295a293a16395a2a13221303210a697a3973296a295769395a250626032926121303210
private theorem box5620_14_gram63_checked : box5620_14_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram63_run (by decide +kernel)

private def box5620_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram62_right.bind (run row5620Orientation.signs 8 0x51a9a132a29595a251203210a293a1639063a697a39776935062603221303210))).map Grid.toRows)
private def box5620_14_gram64_run0 : Option (Grid 12) := box5620_14_gram64_run0Rows.map Grid.ofRows
private theorem box5620_14_gram64_run0_eq : (box5620_14_gram62_right.bind (run row5620Orientation.signs 8 0x51a9a132a29595a251203210a293a1639063a697a39776935062603221303210)) = box5620_14_gram64_run0 := by decide +kernel

private def box5620_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram64_run0.bind (run row5620Orientation.signs 8 0x51a9a132a29595a251203210a293a163))).map Grid.toRows)
private def box5620_14_gram64_run8 : Option (Grid 12) := box5620_14_gram64_run8Rows.map Grid.ofRows
private theorem box5620_14_gram64_run8_eq : (box5620_14_gram64_run0.bind (run row5620Orientation.signs 8 0x51a9a132a29595a251203210a293a163)) = box5620_14_gram64_run8 := by decide +kernel

private theorem box5620_14_gram64_run : box5620_14_gram62_right.bind (run row5620Orientation.signs 16 0x51a9a132a29595a251203210a293a1639063a697a39776935062603221303210) = box5620_14_gram64_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x51a9a132a29595a251203210a293a1639063a697a39776935062603221303210 box5620_14_gram64_run0_eq (box5620_14_gram64_run8_eq)

private def box5620_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram64_run8 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram64_left : Option (Grid 12) := box5620_14_gram64_leftRows.map Grid.ofRows
private theorem box5620_14_gram64_left_eq : splitChild? row5620Orientation.signs box5620_14_gram64_run8 0 0 1 9 (38839610863650) false = box5620_14_gram64_left := by decide +kernel

private def box5620_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram64_run8 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram64_right : Option (Grid 12) := box5620_14_gram64_rightRows.map Grid.ofRows
private theorem box5620_14_gram64_right_eq : splitChild? row5620Orientation.signs box5620_14_gram64_run8 0 0 1 9 (38839610863650) true = box5620_14_gram64_right := by decide +kernel

private def box5620_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram64_left.bind (run row5620Orientation.signs 8 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a2952193a06395a232916091923190319521))).map Grid.toRows)
private def box5620_14_gram65_run0 : Option (Grid 12) := box5620_14_gram65_run0Rows.map Grid.ofRows
private theorem box5620_14_gram65_run0_eq : (box5620_14_gram64_left.bind (run row5620Orientation.signs 8 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a2952193a06395a232916091923190319521)) = box5620_14_gram65_run0 := by decide +kernel

private def box5620_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram65_run0.bind (run row5620Orientation.signs 8 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a295))).map Grid.toRows)
private def box5620_14_gram65_run8 : Option (Grid 12) := box5620_14_gram65_run8Rows.map Grid.ofRows
private theorem box5620_14_gram65_run8_eq : (box5620_14_gram65_run0.bind (run row5620Orientation.signs 8 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a295)) = box5620_14_gram65_run8 := by decide +kernel

private def box5620_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram65_run8.bind (run row5620Orientation.signs 6 0x51a2a1525132a29151a0a190))).map Grid.toRows)
private def box5620_14_gram65_run16 : Option (Grid 12) := box5620_14_gram65_run16Rows.map Grid.ofRows
private theorem box5620_14_gram65_run16_eq : (box5620_14_gram65_run8.bind (run row5620Orientation.signs 6 0x51a2a1525132a29151a0a190)) = box5620_14_gram65_run16 := by decide +kernel

private theorem box5620_14_gram65_run : box5620_14_gram64_left.bind (run row5620Orientation.signs 22 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a2952193a06395a232916091923190319521) = box5620_14_gram65_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a2952193a06395a232916091923190319521 box5620_14_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a295 box5620_14_gram65_run8_eq (box5620_14_gram65_run16_eq))

def box5620_14_gram65 : Tree 12 := .close 22 0x51a2a1525132a29151a0a190213053209210321053a951a950a9a2952193a06395a232916091923190319521
private theorem box5620_14_gram65_checked : box5620_14_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram65_run (by decide +kernel)

private def box5620_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram64_right.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521213051a93296a295a29395a265929261))).map Grid.toRows)
private def box5620_14_gram66_run0 : Option (Grid 12) := box5620_14_gram66_run0Rows.map Grid.ofRows
private theorem box5620_14_gram66_run0_eq : (box5620_14_gram64_right.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521213051a93296a295a29395a265929261)) = box5620_14_gram66_run0 := by decide +kernel

private def box5620_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run0.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521))).map Grid.toRows)
private def box5620_14_gram66_run8 : Option (Grid 12) := box5620_14_gram66_run8Rows.map Grid.ofRows
private theorem box5620_14_gram66_run8_eq : (box5620_14_gram66_run0.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521)) = box5620_14_gram66_run8 := by decide +kernel

private def box5620_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run8.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296))).map Grid.toRows)
private def box5620_14_gram66_run16 : Option (Grid 12) := box5620_14_gram66_run16Rows.map Grid.ofRows
private theorem box5620_14_gram66_run16_eq : (box5620_14_gram66_run8.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296)) = box5620_14_gram66_run16 := by decide +kernel

private def box5620_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run16.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a132))).map Grid.toRows)
private def box5620_14_gram66_run24 : Option (Grid 12) := box5620_14_gram66_run24Rows.map Grid.ofRows
private theorem box5620_14_gram66_run24_eq : (box5620_14_gram66_run16.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a132)) = box5620_14_gram66_run24 := by decide +kernel

private def box5620_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run24.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a13260329521213051203210))).map Grid.toRows)
private def box5620_14_gram66_run32 : Option (Grid 12) := box5620_14_gram66_run32Rows.map Grid.ofRows
private theorem box5620_14_gram66_run32_eq : (box5620_14_gram66_run24.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a13260329521213051203210)) = box5620_14_gram66_run32 := by decide +kernel

private def box5620_14_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run32.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a293))).map Grid.toRows)
private def box5620_14_gram66_run40 : Option (Grid 12) := box5620_14_gram66_run40Rows.map Grid.ofRows
private theorem box5620_14_gram66_run40_eq : (box5620_14_gram66_run32.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a293)) = box5620_14_gram66_run40 := by decide +kernel

private def box5620_14_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run40.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a2536295216521))).map Grid.toRows)
private def box5620_14_gram66_run48 : Option (Grid 12) := box5620_14_gram66_run48Rows.map Grid.ofRows
private theorem box5620_14_gram66_run48_eq : (box5620_14_gram66_run40.bind (run row5620Orientation.signs 8 0xa29595a392a3a293a25395a2536295216521)) = box5620_14_gram66_run48 := by decide +kernel

private def box5620_14_gram66_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram66_run48.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_14_gram66_run56 : Option (Grid 12) := box5620_14_gram66_run56Rows.map Grid.ofRows
private theorem box5620_14_gram66_run56_eq : (box5620_14_gram66_run48.bind (run row5620Orientation.signs 1 0xa295)) = box5620_14_gram66_run56 := by decide +kernel

private theorem box5620_14_gram66_run : box5620_14_gram64_right.bind (run row5620Orientation.signs 57 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521213051a93296a295a29395a265929261) = box5620_14_gram66_run56 :=
  run_from_eq row5620Orientation.signs 8 49 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521213051a93296a295a29395a265929261 box5620_14_gram66_run0_eq (run_from_eq row5620Orientation.signs 8 41 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521 box5620_14_gram66_run8_eq (run_from_eq row5620Orientation.signs 8 33 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296 box5620_14_gram66_run16_eq (run_from_eq row5620Orientation.signs 8 25 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a132 box5620_14_gram66_run24_eq (run_from_eq row5620Orientation.signs 8 17 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a13260329521213051203210 box5620_14_gram66_run32_eq (run_from_eq row5620Orientation.signs 8 9 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a293 box5620_14_gram66_run40_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a392a3a293a25395a2536295216521 box5620_14_gram66_run48_eq (box5620_14_gram66_run56_eq)))))))

def box5620_14_gram66 : Tree 12 := .close 57 0xa29595a392a3a293a25395a253629521652121305120321053a951a9329692a5a29395a25062a1326032952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29365925062a132603292619521213051a93296a295a29395a265929261
private theorem box5620_14_gram66_checked : box5620_14_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram66_run (by decide +kernel)

def box5620_14_gram64 : Tree 12 := .split 16 0x51a9a132a29595a251203210a293a1639063a697a39776935062603221303210 1 9 (38839610863650) box5620_14_gram65 box5620_14_gram66
private theorem box5620_14_gram64_checked : box5620_14_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram64_run box5620_14_gram64_left_eq box5620_14_gram64_right_eq box5620_14_gram65_checked box5620_14_gram66_checked

def box5620_14_gram62 : Tree 12 := .split 27 0x3296a295a29395a265929261213032103296a29595a29261213032103296a293926121303210213032103296a19392612130a3973296 7 9 (-152907215653820) box5620_14_gram63 box5620_14_gram64
private theorem box5620_14_gram62_checked : box5620_14_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram62_run box5620_14_gram62_left_eq box5620_14_gram62_right_eq box5620_14_gram63_checked box5620_14_gram64_checked

def box5620_14_gram50 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5620_14_gram51 box5620_14_gram62
private theorem box5620_14_gram50_checked : box5620_14_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram50_run box5620_14_gram50_left_eq box5620_14_gram50_right_eq box5620_14_gram51_checked box5620_14_gram62_checked

private def box5620_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram49_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_14_gram67_run0 : Option (Grid 12) := box5620_14_gram67_run0Rows.map Grid.ofRows
private theorem box5620_14_gram67_run0_eq : (box5620_14_gram49_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_14_gram67_run0 := by decide +kernel

private theorem box5620_14_gram67_run : box5620_14_gram49_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_14_gram67_run0 :=
  box5620_14_gram67_run0_eq

private def box5620_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram67_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram67_left : Option (Grid 12) := box5620_14_gram67_leftRows.map Grid.ofRows
private theorem box5620_14_gram67_left_eq : splitChild? row5620Orientation.signs box5620_14_gram67_run0 0 0 3 9 (-149939572190111) false = box5620_14_gram67_left := by decide +kernel

private def box5620_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram67_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram67_right : Option (Grid 12) := box5620_14_gram67_rightRows.map Grid.ofRows
private theorem box5620_14_gram67_right_eq : splitChild? row5620Orientation.signs box5620_14_gram67_run0 0 0 3 9 (-149939572190111) true = box5620_14_gram67_right := by decide +kernel

private def box5620_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram67_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram68_run0 : Option (Grid 12) := box5620_14_gram68_run0Rows.map Grid.ofRows
private theorem box5620_14_gram68_run0_eq : (box5620_14_gram67_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram68_run0 := by decide +kernel

private theorem box5620_14_gram68_run : box5620_14_gram67_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram68_run0 :=
  box5620_14_gram68_run0_eq

def box5620_14_gram68 : Tree 12 := .close 1 0x9031
private theorem box5620_14_gram68_checked : box5620_14_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram68_run (by decide +kernel)

private def box5620_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram67_right.bind (run row5620Orientation.signs 8 0x321021303210803121303210a19342902130a39732969063))).map Grid.toRows)
private def box5620_14_gram69_run0 : Option (Grid 12) := box5620_14_gram69_run0Rows.map Grid.ofRows
private theorem box5620_14_gram69_run0_eq : (box5620_14_gram67_right.bind (run row5620Orientation.signs 8 0x321021303210803121303210a19342902130a39732969063)) = box5620_14_gram69_run0 := by decide +kernel

private def box5620_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram69_run0.bind (run row5620Orientation.signs 4 0x3210213032108031))).map Grid.toRows)
private def box5620_14_gram69_run8 : Option (Grid 12) := box5620_14_gram69_run8Rows.map Grid.ofRows
private theorem box5620_14_gram69_run8_eq : (box5620_14_gram69_run0.bind (run row5620Orientation.signs 4 0x3210213032108031)) = box5620_14_gram69_run8 := by decide +kernel

private theorem box5620_14_gram69_run : box5620_14_gram67_right.bind (run row5620Orientation.signs 12 0x321021303210803121303210a19342902130a39732969063) = box5620_14_gram69_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x321021303210803121303210a19342902130a39732969063 box5620_14_gram69_run0_eq (box5620_14_gram69_run8_eq)

private def box5620_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram69_run8 0 0 7 9 (-152907215653820) false).map Grid.toRows)
private def box5620_14_gram69_left : Option (Grid 12) := box5620_14_gram69_leftRows.map Grid.ofRows
private theorem box5620_14_gram69_left_eq : splitChild? row5620Orientation.signs box5620_14_gram69_run8 0 0 7 9 (-152907215653820) false = box5620_14_gram69_left := by decide +kernel

private def box5620_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram69_run8 0 0 7 9 (-152907215653820) true).map Grid.toRows)
private def box5620_14_gram69_right : Option (Grid 12) := box5620_14_gram69_rightRows.map Grid.ofRows
private theorem box5620_14_gram69_right_eq : splitChild? row5620Orientation.signs box5620_14_gram69_run8 0 0 7 9 (-152907215653820) true = box5620_14_gram69_right := by decide +kernel

private def box5620_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram69_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_14_gram70_run0 : Option (Grid 12) := box5620_14_gram70_run0Rows.map Grid.ofRows
private theorem box5620_14_gram70_run0_eq : (box5620_14_gram69_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_14_gram70_run0 := by decide +kernel

private theorem box5620_14_gram70_run : box5620_14_gram69_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_14_gram70_run0 :=
  box5620_14_gram70_run0_eq

private def box5620_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram70_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram70_left : Option (Grid 12) := box5620_14_gram70_leftRows.map Grid.ofRows
private theorem box5620_14_gram70_left_eq : splitChild? row5620Orientation.signs box5620_14_gram70_run0 0 0 1 9 (58962108073530) false = box5620_14_gram70_left := by decide +kernel

private def box5620_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram70_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram70_right : Option (Grid 12) := box5620_14_gram70_rightRows.map Grid.ofRows
private theorem box5620_14_gram70_right_eq : splitChild? row5620Orientation.signs box5620_14_gram70_run0 0 0 1 9 (58962108073530) true = box5620_14_gram70_right := by decide +kernel

private theorem box5620_14_gram71_run : box5620_14_gram70_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram70_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram70_left

private def box5620_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram70_left 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram71_left : Option (Grid 12) := box5620_14_gram71_leftRows.map Grid.ofRows
private theorem box5620_14_gram71_left_eq : splitChild? row5620Orientation.signs box5620_14_gram70_left 0 0 3 9 (-140041263931378) false = box5620_14_gram71_left := by decide +kernel

private def box5620_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram70_left 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram71_right : Option (Grid 12) := box5620_14_gram71_rightRows.map Grid.ofRows
private theorem box5620_14_gram71_right_eq : splitChild? row5620Orientation.signs box5620_14_gram70_left 0 0 3 9 (-140041263931378) true = box5620_14_gram71_right := by decide +kernel

private def box5620_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram71_left.bind (run row5620Orientation.signs 8 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9a697a39776937293a193609390639031))).map Grid.toRows)
private def box5620_14_gram72_run0 : Option (Grid 12) := box5620_14_gram72_run0Rows.map Grid.ofRows
private theorem box5620_14_gram72_run0_eq : (box5620_14_gram71_left.bind (run row5620Orientation.signs 8 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9a697a39776937293a193609390639031)) = box5620_14_gram72_run0 := by decide +kernel

private def box5620_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram72_run0.bind (run row5620Orientation.signs 8 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9))).map Grid.toRows)
private def box5620_14_gram72_run8 : Option (Grid 12) := box5620_14_gram72_run8Rows.map Grid.ofRows
private theorem box5620_14_gram72_run8_eq : (box5620_14_gram72_run0.bind (run row5620Orientation.signs 8 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9)) = box5620_14_gram72_run8 := by decide +kernel

private def box5620_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram72_run8.bind (run row5620Orientation.signs 7 0x763272a932a992a5a29595a2a291))).map Grid.toRows)
private def box5620_14_gram72_run16 : Option (Grid 12) := box5620_14_gram72_run16Rows.map Grid.ofRows
private theorem box5620_14_gram72_run16_eq : (box5620_14_gram72_run8.bind (run row5620Orientation.signs 7 0x763272a932a992a5a29595a2a291)) = box5620_14_gram72_run16 := by decide +kernel

private theorem box5620_14_gram72_run : box5620_14_gram71_left.bind (run row5620Orientation.signs 23 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9a697a39776937293a193609390639031) = box5620_14_gram72_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9a697a39776937293a193609390639031 box5620_14_gram72_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9 box5620_14_gram72_run8_eq (box5620_14_gram72_run16_eq))

def box5620_14_gram72 : Tree 12 := .close 23 0x763272a932a992a5a29595a2a291952151a0a1767163a0635062219051a9a697a39776937293a193609390639031
private theorem box5620_14_gram72_checked : box5620_14_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram72_run (by decide +kernel)

private def box5620_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram71_right.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a29371635062a13260322130a39732967693a293))).map Grid.toRows)
private def box5620_14_gram73_run0 : Option (Grid 12) := box5620_14_gram73_run0Rows.map Grid.ofRows
private theorem box5620_14_gram73_run0_eq : (box5620_14_gram71_right.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a29371635062a13260322130a39732967693a293)) = box5620_14_gram73_run0 := by decide +kernel

private def box5620_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram73_run0.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a2937163))).map Grid.toRows)
private def box5620_14_gram73_run8 : Option (Grid 12) := box5620_14_gram73_run8Rows.map Grid.ofRows
private theorem box5620_14_gram73_run8_eq : (box5620_14_gram73_run0.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a2937163)) = box5620_14_gram73_run8 := by decide +kernel

private def box5620_14_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram73_run8.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a29521))).map Grid.toRows)
private def box5620_14_gram73_run16 : Option (Grid 12) := box5620_14_gram73_run16Rows.map Grid.ofRows
private theorem box5620_14_gram73_run16_eq : (box5620_14_gram73_run8.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a29521)) = box5620_14_gram73_run16 := by decide +kernel

private def box5620_14_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram73_run16.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a9))).map Grid.toRows)
private def box5620_14_gram73_run24 : Option (Grid 12) := box5620_14_gram73_run24Rows.map Grid.ofRows
private theorem box5620_14_gram73_run24_eq : (box5620_14_gram73_run16.bind (run row5620Orientation.signs 8 0x71a27192a1525132a29121305320512053a972a9)) = box5620_14_gram73_run24 := by decide +kernel

private def box5620_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram73_run24.bind (run row5620Orientation.signs 2 0x71a27192))).map Grid.toRows)
private def box5620_14_gram73_run32 : Option (Grid 12) := box5620_14_gram73_run32Rows.map Grid.ofRows
private theorem box5620_14_gram73_run32_eq : (box5620_14_gram73_run24.bind (run row5620Orientation.signs 2 0x71a27192)) = box5620_14_gram73_run32 := by decide +kernel

private theorem box5620_14_gram73_run : box5620_14_gram71_right.bind (run row5620Orientation.signs 34 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a29371635062a13260322130a39732967693a293) = box5620_14_gram73_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a29371635062a13260322130a39732967693a293 box5620_14_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a2937163 box5620_14_gram73_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a29521 box5620_14_gram73_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x71a27192a1525132a29121305320512053a972a9 box5620_14_gram73_run24_eq (box5620_14_gram73_run32_eq))))

def box5620_14_gram73 : Tree 12 := .close 34 0x71a27192a1525132a29121305320512053a972a951a9329692a5a295a293729395a2952121305120321051a9a176a693a29371635062a13260322130a39732967693a293
private theorem box5620_14_gram73_checked : box5620_14_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram73_run (by decide +kernel)

def box5620_14_gram71 : Tree 12 := .split 0 0x0 3 9 (-140041263931378) box5620_14_gram72 box5620_14_gram73
private theorem box5620_14_gram71_checked : box5620_14_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram71_run box5620_14_gram71_left_eq box5620_14_gram71_right_eq box5620_14_gram72_checked box5620_14_gram73_checked

private def box5620_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram70_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram74_run0 : Option (Grid 12) := box5620_14_gram74_run0Rows.map Grid.ofRows
private theorem box5620_14_gram74_run0_eq : (box5620_14_gram70_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram74_run0 := by decide +kernel

private def box5620_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram74_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram74_run8 : Option (Grid 12) := box5620_14_gram74_run8Rows.map Grid.ofRows
private theorem box5620_14_gram74_run8_eq : (box5620_14_gram74_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram74_run8 := by decide +kernel

private def box5620_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram74_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram74_run16 : Option (Grid 12) := box5620_14_gram74_run16Rows.map Grid.ofRows
private theorem box5620_14_gram74_run16_eq : (box5620_14_gram74_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram74_run16 := by decide +kernel

private def box5620_14_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram74_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram74_run24 : Option (Grid 12) := box5620_14_gram74_run24Rows.map Grid.ofRows
private theorem box5620_14_gram74_run24_eq : (box5620_14_gram74_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram74_run24 := by decide +kernel

private theorem box5620_14_gram74_run : box5620_14_gram70_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram74_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram74_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram74_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram74_run16_eq (box5620_14_gram74_run24_eq)))

def box5620_14_gram74 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram74_checked : box5620_14_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram74_run (by decide +kernel)

def box5620_14_gram70 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 1 9 (58962108073530) box5620_14_gram71 box5620_14_gram74
private theorem box5620_14_gram70_checked : box5620_14_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram70_run box5620_14_gram70_left_eq box5620_14_gram70_right_eq box5620_14_gram71_checked box5620_14_gram74_checked

private def box5620_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram69_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_14_gram75_run0 : Option (Grid 12) := box5620_14_gram75_run0Rows.map Grid.ofRows
private theorem box5620_14_gram75_run0_eq : (box5620_14_gram69_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_14_gram75_run0 := by decide +kernel

private theorem box5620_14_gram75_run : box5620_14_gram69_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_14_gram75_run0 :=
  box5620_14_gram75_run0_eq

private def box5620_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram75_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram75_left : Option (Grid 12) := box5620_14_gram75_leftRows.map Grid.ofRows
private theorem box5620_14_gram75_left_eq : splitChild? row5620Orientation.signs box5620_14_gram75_run0 0 0 1 9 (58962108073530) false = box5620_14_gram75_left := by decide +kernel

private def box5620_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram75_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram75_right : Option (Grid 12) := box5620_14_gram75_rightRows.map Grid.ofRows
private theorem box5620_14_gram75_right_eq : splitChild? row5620Orientation.signs box5620_14_gram75_run0 0 0 1 9 (58962108073530) true = box5620_14_gram75_right := by decide +kernel

private theorem box5620_14_gram76_run : box5620_14_gram75_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram75_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram75_left

private def box5620_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram75_left 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram76_left : Option (Grid 12) := box5620_14_gram76_leftRows.map Grid.ofRows
private theorem box5620_14_gram76_left_eq : splitChild? row5620Orientation.signs box5620_14_gram75_left 0 0 3 9 (-140041263931378) false = box5620_14_gram76_left := by decide +kernel

private def box5620_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram75_left 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram76_right : Option (Grid 12) := box5620_14_gram76_rightRows.map Grid.ofRows
private theorem box5620_14_gram76_right_eq : splitChild? row5620Orientation.signs box5620_14_gram75_left 0 0 3 9 (-140041263931378) true = box5620_14_gram76_right := by decide +kernel

private def box5620_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram76_left.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9a697a3977693a293a193609390639031))).map Grid.toRows)
private def box5620_14_gram77_run0 : Option (Grid 12) := box5620_14_gram77_run0Rows.map Grid.ofRows
private theorem box5620_14_gram77_run0_eq : (box5620_14_gram76_left.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9a697a3977693a293a193609390639031)) = box5620_14_gram77_run0 := by decide +kernel

private def box5620_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram77_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9))).map Grid.toRows)
private def box5620_14_gram77_run8 : Option (Grid 12) := box5620_14_gram77_run8Rows.map Grid.ofRows
private theorem box5620_14_gram77_run8_eq : (box5620_14_gram77_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9)) = box5620_14_gram77_run8 := by decide +kernel

private def box5620_14_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram77_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a0))).map Grid.toRows)
private def box5620_14_gram77_run16 : Option (Grid 12) := box5620_14_gram77_run16Rows.map Grid.ofRows
private theorem box5620_14_gram77_run16_eq : (box5620_14_gram77_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a0)) = box5620_14_gram77_run16 := by decide +kernel

private def box5620_14_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram77_run16.bind (run row5620Orientation.signs 2 0x32a9a297))).map Grid.toRows)
private def box5620_14_gram77_run24 : Option (Grid 12) := box5620_14_gram77_run24Rows.map Grid.ofRows
private theorem box5620_14_gram77_run24_eq : (box5620_14_gram77_run16.bind (run row5620Orientation.signs 2 0x32a9a297)) = box5620_14_gram77_run24 := by decide +kernel

private theorem box5620_14_gram77_run : box5620_14_gram76_left.bind (run row5620Orientation.signs 26 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9a697a3977693a293a193609390639031) = box5620_14_gram77_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9a697a3977693a293a193609390639031 box5620_14_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9 box5620_14_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x32a9a29792a572a5a295729395a2a291952151a0 box5620_14_gram77_run16_eq (box5620_14_gram77_run24_eq)))

def box5620_14_gram77 : Tree 12 := .close 26 0x32a9a29792a572a5a295729395a2a291952151a07590a1767163a06395a25062219051a9a697a3977693a293a193609390639031
private theorem box5620_14_gram77_checked : box5620_14_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram77_run (by decide +kernel)

private def box5620_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram76_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a98194816250629832a13260322130a3973296a2938293))).map Grid.toRows)
private def box5620_14_gram78_run0 : Option (Grid 12) := box5620_14_gram78_run0Rows.map Grid.ofRows
private theorem box5620_14_gram78_run0_eq : (box5620_14_gram76_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a98194816250629832a13260322130a3973296a2938293)) = box5620_14_gram78_run0 := by decide +kernel

private def box5620_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram78_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a9819481625062))).map Grid.toRows)
private def box5620_14_gram78_run8 : Option (Grid 12) := box5620_14_gram78_run8Rows.map Grid.ofRows
private theorem box5620_14_gram78_run8_eq : (box5620_14_gram78_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a9819481625062)) = box5620_14_gram78_run8 := by decide +kernel

private def box5620_14_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram78_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841))).map Grid.toRows)
private def box5620_14_gram78_run16 : Option (Grid 12) := box5620_14_gram78_run16Rows.map Grid.ofRows
private theorem box5620_14_gram78_run16_eq : (box5620_14_gram78_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932969286a1329841)) = box5620_14_gram78_run16 := by decide +kernel

private def box5620_14_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram78_run16.bind (run row5620Orientation.signs 4 0x329692a5a2939521))).map Grid.toRows)
private def box5620_14_gram78_run24 : Option (Grid 12) := box5620_14_gram78_run24Rows.map Grid.ofRows
private theorem box5620_14_gram78_run24_eq : (box5620_14_gram78_run16.bind (run row5620Orientation.signs 4 0x329692a5a2939521)) = box5620_14_gram78_run24 := by decide +kernel

private theorem box5620_14_gram78_run : box5620_14_gram76_right.bind (run row5620Orientation.signs 28 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a98194816250629832a13260322130a3973296a2938293) = box5620_14_gram78_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a98194816250629832a13260322130a3973296a2938293 box5620_14_gram78_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a9819481625062 box5620_14_gram78_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x329692a5a293952121305120321051a932969286a1329841 box5620_14_gram78_run16_eq (box5620_14_gram78_run24_eq)))

def box5620_14_gram78 : Tree 12 := .close 28 0x329692a5a293952121305120321051a932969286a1329841952121305120321051a98194816250629832a13260322130a3973296a2938293
private theorem box5620_14_gram78_checked : box5620_14_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram78_run (by decide +kernel)

def box5620_14_gram76 : Tree 12 := .split 0 0x0 3 9 (-140041263931378) box5620_14_gram77 box5620_14_gram78
private theorem box5620_14_gram76_checked : box5620_14_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram76_run box5620_14_gram76_left_eq box5620_14_gram76_right_eq box5620_14_gram77_checked box5620_14_gram78_checked

private def box5620_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram75_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram79_run0 : Option (Grid 12) := box5620_14_gram79_run0Rows.map Grid.ofRows
private theorem box5620_14_gram79_run0_eq : (box5620_14_gram75_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram79_run0 := by decide +kernel

private def box5620_14_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram79_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram79_run8 : Option (Grid 12) := box5620_14_gram79_run8Rows.map Grid.ofRows
private theorem box5620_14_gram79_run8_eq : (box5620_14_gram79_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram79_run8 := by decide +kernel

private def box5620_14_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram79_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram79_run16 : Option (Grid 12) := box5620_14_gram79_run16Rows.map Grid.ofRows
private theorem box5620_14_gram79_run16_eq : (box5620_14_gram79_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram79_run16 := by decide +kernel

private def box5620_14_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram79_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram79_run24 : Option (Grid 12) := box5620_14_gram79_run24Rows.map Grid.ofRows
private theorem box5620_14_gram79_run24_eq : (box5620_14_gram79_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram79_run24 := by decide +kernel

private theorem box5620_14_gram79_run : box5620_14_gram75_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram79_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram79_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram79_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram79_run16_eq (box5620_14_gram79_run24_eq)))

def box5620_14_gram79 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram79_checked : box5620_14_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram79_run (by decide +kernel)

def box5620_14_gram75 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 1 9 (58962108073530) box5620_14_gram76 box5620_14_gram79
private theorem box5620_14_gram75_checked : box5620_14_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram75_run box5620_14_gram75_left_eq box5620_14_gram75_right_eq box5620_14_gram76_checked box5620_14_gram79_checked

def box5620_14_gram69 : Tree 12 := .split 12 0x321021303210803121303210a19342902130a39732969063 7 9 (-152907215653820) box5620_14_gram70 box5620_14_gram75
private theorem box5620_14_gram69_checked : box5620_14_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram69_run box5620_14_gram69_left_eq box5620_14_gram69_right_eq box5620_14_gram70_checked box5620_14_gram75_checked

def box5620_14_gram67 : Tree 12 := .split 3 0x403181944391 3 9 (-149939572190111) box5620_14_gram68 box5620_14_gram69
private theorem box5620_14_gram67_checked : box5620_14_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram67_run box5620_14_gram67_left_eq box5620_14_gram67_right_eq box5620_14_gram68_checked box5620_14_gram69_checked

def box5620_14_gram49 : Tree 12 := .split 0 0x0 1 9 (48900859468590) box5620_14_gram50 box5620_14_gram67
theorem box5620_14_gram49_checked : box5620_14_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram49_run box5620_14_gram49_left_eq box5620_14_gram49_right_eq box5620_14_gram50_checked box5620_14_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

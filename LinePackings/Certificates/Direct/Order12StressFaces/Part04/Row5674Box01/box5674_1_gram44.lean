module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

/-! # Gram checks for row 5674 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram0_right.bind (run row5674Orientation.signs 8 0x603232103261723021303210326121303210326121303210))).map Grid.toRows)
private def box5674_1_gram44_run0 : Option (Grid 12) := box5674_1_gram44_run0Rows.map Grid.ofRows
private theorem box5674_1_gram44_run0_eq : (box5674_1_gram0_right.bind (run row5674Orientation.signs 8 0x603232103261723021303210326121303210326121303210)) = box5674_1_gram44_run0 := by decide +kernel

private def box5674_1_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram44_run0.bind (run row5674Orientation.signs 4 0x6032321032617230))).map Grid.toRows)
private def box5674_1_gram44_run8 : Option (Grid 12) := box5674_1_gram44_run8Rows.map Grid.ofRows
private theorem box5674_1_gram44_run8_eq : (box5674_1_gram44_run0.bind (run row5674Orientation.signs 4 0x6032321032617230)) = box5674_1_gram44_run8 := by decide +kernel

private theorem box5674_1_gram44_run : box5674_1_gram0_right.bind (run row5674Orientation.signs 12 0x603232103261723021303210326121303210326121303210) = box5674_1_gram44_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x603232103261723021303210326121303210326121303210 box5674_1_gram44_run0_eq (box5674_1_gram44_run8_eq)

private def box5674_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_run8 0 0 1 9 (104544126555601) false).map Grid.toRows)
private def box5674_1_gram44_left : Option (Grid 12) := box5674_1_gram44_leftRows.map Grid.ofRows
private theorem box5674_1_gram44_left_eq : splitChild? row5674Orientation.signs box5674_1_gram44_run8 0 0 1 9 (104544126555601) false = box5674_1_gram44_left := by decide +kernel

private def box5674_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_run8 0 0 1 9 (104544126555601) true).map Grid.toRows)
private def box5674_1_gram44_right : Option (Grid 12) := box5674_1_gram44_rightRows.map Grid.ofRows
private theorem box5674_1_gram44_right_eq : splitChild? row5674Orientation.signs box5674_1_gram44_run8 0 0 1 9 (104544126555601) true = box5674_1_gram44_right := by decide +kernel

private theorem box5674_1_gram45_run : box5674_1_gram44_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram44_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram44_left

private def box5674_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_left 0 0 3 9 (-130982063412074) false).map Grid.toRows)
private def box5674_1_gram45_left : Option (Grid 12) := box5674_1_gram45_leftRows.map Grid.ofRows
private theorem box5674_1_gram45_left_eq : splitChild? row5674Orientation.signs box5674_1_gram44_left 0 0 3 9 (-130982063412074) false = box5674_1_gram45_left := by decide +kernel

private def box5674_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_left 0 0 3 9 (-130982063412074) true).map Grid.toRows)
private def box5674_1_gram45_right : Option (Grid 12) := box5674_1_gram45_rightRows.map Grid.ofRows
private theorem box5674_1_gram45_right_eq : splitChild? row5674Orientation.signs box5674_1_gram44_left 0 0 3 9 (-130982063412074) true = box5674_1_gram45_right := by decide +kernel

private def box5674_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram45_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_1_gram46_run0 : Option (Grid 12) := box5674_1_gram46_run0Rows.map Grid.ofRows
private theorem box5674_1_gram46_run0_eq : (box5674_1_gram45_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_1_gram46_run0 := by decide +kernel

private theorem box5674_1_gram46_run : box5674_1_gram45_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_1_gram46_run0 :=
  box5674_1_gram46_run0_eq

private def box5674_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram46_run0 0 0 7 9 (-63228328816982) false).map Grid.toRows)
private def box5674_1_gram46_left : Option (Grid 12) := box5674_1_gram46_leftRows.map Grid.ofRows
private theorem box5674_1_gram46_left_eq : splitChild? row5674Orientation.signs box5674_1_gram46_run0 0 0 7 9 (-63228328816982) false = box5674_1_gram46_left := by decide +kernel

private def box5674_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram46_run0 0 0 7 9 (-63228328816982) true).map Grid.toRows)
private def box5674_1_gram46_right : Option (Grid 12) := box5674_1_gram46_rightRows.map Grid.ofRows
private theorem box5674_1_gram46_right_eq : splitChild? row5674Orientation.signs box5674_1_gram46_run0 0 0 7 9 (-63228328816982) true = box5674_1_gram46_right := by decide +kernel

private theorem box5674_1_gram47_run : box5674_1_gram46_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram46_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram46_left

private def box5674_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram46_left 0 0 1 9 (59612430392620) false).map Grid.toRows)
private def box5674_1_gram47_left : Option (Grid 12) := box5674_1_gram47_leftRows.map Grid.ofRows
private theorem box5674_1_gram47_left_eq : splitChild? row5674Orientation.signs box5674_1_gram46_left 0 0 1 9 (59612430392620) false = box5674_1_gram47_left := by decide +kernel

private def box5674_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram46_left 0 0 1 9 (59612430392620) true).map Grid.toRows)
private def box5674_1_gram47_right : Option (Grid 12) := box5674_1_gram47_rightRows.map Grid.ofRows
private theorem box5674_1_gram47_right_eq : splitChild? row5674Orientation.signs box5674_1_gram46_left 0 0 1 9 (59612430392620) true = box5674_1_gram47_right := by decide +kernel

private def box5674_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram47_left.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_1_gram48_run0 : Option (Grid 12) := box5674_1_gram48_run0Rows.map Grid.ofRows
private theorem box5674_1_gram48_run0_eq : (box5674_1_gram47_left.bind (run row5674Orientation.signs 1 0x9261)) = box5674_1_gram48_run0 := by decide +kernel

private theorem box5674_1_gram48_run : box5674_1_gram47_left.bind (run row5674Orientation.signs 1 0x9261) = box5674_1_gram48_run0 :=
  box5674_1_gram48_run0_eq

private def box5674_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram48_run0 0 0 3 9 (-167754409182227) false).map Grid.toRows)
private def box5674_1_gram48_left : Option (Grid 12) := box5674_1_gram48_leftRows.map Grid.ofRows
private theorem box5674_1_gram48_left_eq : splitChild? row5674Orientation.signs box5674_1_gram48_run0 0 0 3 9 (-167754409182227) false = box5674_1_gram48_left := by decide +kernel

private def box5674_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram48_run0 0 0 3 9 (-167754409182227) true).map Grid.toRows)
private def box5674_1_gram48_right : Option (Grid 12) := box5674_1_gram48_rightRows.map Grid.ofRows
private theorem box5674_1_gram48_right_eq : splitChild? row5674Orientation.signs box5674_1_gram48_run0 0 0 3 9 (-167754409182227) true = box5674_1_gram48_right := by decide +kernel

private def box5674_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram48_left.bind (run row5674Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290a697a397719690767693907397639063))).map Grid.toRows)
private def box5674_1_gram49_run0 : Option (Grid 12) := box5674_1_gram49_run0Rows.map Grid.ofRows
private theorem box5674_1_gram49_run0_eq : (box5674_1_gram48_left.bind (run row5674Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290a697a397719690767693907397639063)) = box5674_1_gram49_run0 := by decide +kernel

private def box5674_1_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram49_run0.bind (run row5674Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290))).map Grid.toRows)
private def box5674_1_gram49_run8 : Option (Grid 12) := box5674_1_gram49_run8Rows.map Grid.ofRows
private theorem box5674_1_gram49_run8_eq : (box5674_1_gram49_run0.bind (run row5674Orientation.signs 8 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290)) = box5674_1_gram49_run8 := by decide +kernel

private def box5674_1_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram49_run8.bind (run row5674Orientation.signs 6 0x72a5759095a250a2a092a297))).map Grid.toRows)
private def box5674_1_gram49_run16 : Option (Grid 12) := box5674_1_gram49_run16Rows.map Grid.ofRows
private theorem box5674_1_gram49_run16_eq : (box5674_1_gram49_run8.bind (run row5674Orientation.signs 6 0x72a5759095a250a2a092a297)) = box5674_1_gram49_run16 := by decide +kernel

private theorem box5674_1_gram49_run : box5674_1_gram48_left.bind (run row5674Orientation.signs 22 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290a697a397719690767693907397639063) = box5674_1_gram49_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290a697a397719690767693907397639063 box5674_1_gram49_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290 box5674_1_gram49_run8_eq (box5674_1_gram49_run16_eq))

def box5674_1_gram49 : Tree 12 := .close 22 0x72a5759095a250a2a092a297a097a29595a2a291a091a176a1737290a697a397719690767693907397639063
private theorem box5674_1_gram49_checked : box5674_1_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram49_run (by decide +kernel)

private def box5674_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram48_right.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063))).map Grid.toRows)
private def box5674_1_gram50_run0 : Option (Grid 12) := box5674_1_gram50_run0Rows.map Grid.ofRows
private theorem box5674_1_gram50_run0_eq : (box5674_1_gram48_right.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063)) = box5674_1_gram50_run0 := by decide +kernel

private def box5674_1_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_run0.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691))).map Grid.toRows)
private def box5674_1_gram50_run8 : Option (Grid 12) := box5674_1_gram50_run8Rows.map Grid.ofRows
private theorem box5674_1_gram50_run8_eq : (box5674_1_gram50_run0.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691)) = box5674_1_gram50_run8 := by decide +kernel

private def box5674_1_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_run8.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691))).map Grid.toRows)
private def box5674_1_gram50_run16 : Option (Grid 12) := box5674_1_gram50_run16Rows.map Grid.ofRows
private theorem box5674_1_gram50_run16_eq : (box5674_1_gram50_run8.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691)) = box5674_1_gram50_run16 := by decide +kernel

private def box5674_1_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_run16.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2))).map Grid.toRows)
private def box5674_1_gram50_run24 : Option (Grid 12) := box5674_1_gram50_run24Rows.map Grid.ofRows
private theorem box5674_1_gram50_run24_eq : (box5674_1_gram50_run16.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2)) = box5674_1_gram50_run24 := by decide +kernel

private def box5674_1_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_run24.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291))).map Grid.toRows)
private def box5674_1_gram50_run32 : Option (Grid 12) := box5674_1_gram50_run32Rows.map Grid.ofRows
private theorem box5674_1_gram50_run32_eq : (box5674_1_gram50_run24.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291)) = box5674_1_gram50_run32 := by decide +kernel

private def box5674_1_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_run32.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a29072))).map Grid.toRows)
private def box5674_1_gram50_run40 : Option (Grid 12) := box5674_1_gram50_run40Rows.map Grid.ofRows
private theorem box5674_1_gram50_run40_eq : (box5674_1_gram50_run32.bind (run row5674Orientation.signs 8 0x329772a5a29192617590219095a29072)) = box5674_1_gram50_run40 := by decide +kernel

private theorem box5674_1_gram50_run : box5674_1_gram48_right.bind (run row5674Orientation.signs 48 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063) = box5674_1_gram50_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063 box5674_1_gram50_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a691 box5674_1_gram50_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a691 box5674_1_gram50_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a2 box5674_1_gram50_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291 box5674_1_gram50_run32_eq (box5674_1_gram50_run40_eq)))))

private def box5674_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram50_run40 0 0 7 9 (-86416036703996) false).map Grid.toRows)
private def box5674_1_gram50_left : Option (Grid 12) := box5674_1_gram50_leftRows.map Grid.ofRows
private theorem box5674_1_gram50_left_eq : splitChild? row5674Orientation.signs box5674_1_gram50_run40 0 0 7 9 (-86416036703996) false = box5674_1_gram50_left := by decide +kernel

private def box5674_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram50_run40 0 0 7 9 (-86416036703996) true).map Grid.toRows)
private def box5674_1_gram50_right : Option (Grid 12) := box5674_1_gram50_rightRows.map Grid.ofRows
private theorem box5674_1_gram50_right_eq : splitChild? row5674Orientation.signs box5674_1_gram50_run40 0 0 7 9 (-86416036703996) true = box5674_1_gram50_right := by decide +kernel

private def box5674_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_left.bind (run row5674Orientation.signs 3 0x973292703210))).map Grid.toRows)
private def box5674_1_gram51_run0 : Option (Grid 12) := box5674_1_gram51_run0Rows.map Grid.ofRows
private theorem box5674_1_gram51_run0_eq : (box5674_1_gram50_left.bind (run row5674Orientation.signs 3 0x973292703210)) = box5674_1_gram51_run0 := by decide +kernel

private theorem box5674_1_gram51_run : box5674_1_gram50_left.bind (run row5674Orientation.signs 3 0x973292703210) = box5674_1_gram51_run0 :=
  box5674_1_gram51_run0_eq

def box5674_1_gram51 : Tree 12 := .close 3 0x973292703210
private theorem box5674_1_gram51_checked : box5674_1_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram51_run (by decide +kernel)

private def box5674_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram50_right.bind (run row5674Orientation.signs 6 0x973297217290927021303210))).map Grid.toRows)
private def box5674_1_gram52_run0 : Option (Grid 12) := box5674_1_gram52_run0Rows.map Grid.ofRows
private theorem box5674_1_gram52_run0_eq : (box5674_1_gram50_right.bind (run row5674Orientation.signs 6 0x973297217290927021303210)) = box5674_1_gram52_run0 := by decide +kernel

private theorem box5674_1_gram52_run : box5674_1_gram50_right.bind (run row5674Orientation.signs 6 0x973297217290927021303210) = box5674_1_gram52_run0 :=
  box5674_1_gram52_run0_eq

def box5674_1_gram52 : Tree 12 := .close 6 0x973297217290927021303210
private theorem box5674_1_gram52_checked : box5674_1_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram52_run (by decide +kernel)

def box5674_1_gram50 : Tree 12 := .split 48 0x329772a5a29192617590219095a2907272a5a2917590a176a29595a2a691a291a176a29595a2a691a291a176a29595a250626032a691a29172903210a176a6912190a176a691a176a6919261a176a6912190a176a173a697a397719676939063 7 9 (-86416036703996) box5674_1_gram51 box5674_1_gram52
private theorem box5674_1_gram50_checked : box5674_1_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram50_run box5674_1_gram50_left_eq box5674_1_gram50_right_eq box5674_1_gram51_checked box5674_1_gram52_checked

def box5674_1_gram48 : Tree 12 := .split 1 0x9261 3 9 (-167754409182227) box5674_1_gram49 box5674_1_gram50
private theorem box5674_1_gram48_checked : box5674_1_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram48_run box5674_1_gram48_left_eq box5674_1_gram48_right_eq box5674_1_gram49_checked box5674_1_gram50_checked

private theorem box5674_1_gram53_run : box5674_1_gram47_right.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram47_right :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram47_right

private def box5674_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram47_right 0 0 3 9 (-159724147014516) false).map Grid.toRows)
private def box5674_1_gram53_left : Option (Grid 12) := box5674_1_gram53_leftRows.map Grid.ofRows
private theorem box5674_1_gram53_left_eq : splitChild? row5674Orientation.signs box5674_1_gram47_right 0 0 3 9 (-159724147014516) false = box5674_1_gram53_left := by decide +kernel

private def box5674_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram47_right 0 0 3 9 (-159724147014516) true).map Grid.toRows)
private def box5674_1_gram53_right : Option (Grid 12) := box5674_1_gram53_rightRows.map Grid.ofRows
private theorem box5674_1_gram53_right_eq : splitChild? row5674Orientation.signs box5674_1_gram47_right 0 0 3 9 (-159724147014516) true = box5674_1_gram53_right := by decide +kernel

private def box5674_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram53_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_1_gram54_run0 : Option (Grid 12) := box5674_1_gram54_run0Rows.map Grid.ofRows
private theorem box5674_1_gram54_run0_eq : (box5674_1_gram53_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_1_gram54_run0 := by decide +kernel

private theorem box5674_1_gram54_run : box5674_1_gram53_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_1_gram54_run0 :=
  box5674_1_gram54_run0_eq

def box5674_1_gram54 : Tree 12 := .close 1 0x9031
private theorem box5674_1_gram54_checked : box5674_1_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram54_run (by decide +kernel)

private def box5674_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram53_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b062b932b263b396b932b2634290b3967163b932439140917693b29391739063))).map Grid.toRows)
private def box5674_1_gram55_run0 : Option (Grid 12) := box5674_1_gram55_run0Rows.map Grid.ofRows
private theorem box5674_1_gram55_run0_eq : (box5674_1_gram53_right.bind (run row5674Orientation.signs 8 0xb073b263b796b396b062b932b263b396b932b2634290b3967163b932439140917693b29391739063)) = box5674_1_gram55_run0 := by decide +kernel

private def box5674_1_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram55_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b062b932b263b396b932b2634290b396))).map Grid.toRows)
private def box5674_1_gram55_run8 : Option (Grid 12) := box5674_1_gram55_run8Rows.map Grid.ofRows
private theorem box5674_1_gram55_run8_eq : (box5674_1_gram55_run0.bind (run row5674Orientation.signs 8 0xb073b263b796b396b062b932b263b396b932b2634290b396)) = box5674_1_gram55_run8 := by decide +kernel

private def box5674_1_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram55_run8.bind (run row5674Orientation.signs 4 0xb073b263b796b396))).map Grid.toRows)
private def box5674_1_gram55_run16 : Option (Grid 12) := box5674_1_gram55_run16Rows.map Grid.ofRows
private theorem box5674_1_gram55_run16_eq : (box5674_1_gram55_run8.bind (run row5674Orientation.signs 4 0xb073b263b796b396)) = box5674_1_gram55_run16 := by decide +kernel

private theorem box5674_1_gram55_run : box5674_1_gram53_right.bind (run row5674Orientation.signs 20 0xb073b263b796b396b062b932b263b396b932b2634290b3967163b932439140917693b29391739063) = box5674_1_gram55_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xb073b263b796b396b062b932b263b396b932b2634290b3967163b932439140917693b29391739063 box5674_1_gram55_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xb073b263b796b396b062b932b263b396b932b2634290b396 box5674_1_gram55_run8_eq (box5674_1_gram55_run16_eq))

private def box5674_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram55_run16 0 0 7 9 (-86416036703996) false).map Grid.toRows)
private def box5674_1_gram55_left : Option (Grid 12) := box5674_1_gram55_leftRows.map Grid.ofRows
private theorem box5674_1_gram55_left_eq : splitChild? row5674Orientation.signs box5674_1_gram55_run16 0 0 7 9 (-86416036703996) false = box5674_1_gram55_left := by decide +kernel

private def box5674_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram55_run16 0 0 7 9 (-86416036703996) true).map Grid.toRows)
private def box5674_1_gram55_right : Option (Grid 12) := box5674_1_gram55_rightRows.map Grid.ofRows
private theorem box5674_1_gram55_right_eq : splitChild? row5674Orientation.signs box5674_1_gram55_run16 0 0 7 9 (-86416036703996) true = box5674_1_gram55_right := by decide +kernel

private def box5674_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram55_left.bind (run row5674Orientation.signs 7 0xb430b07371634391b79676939173))).map Grid.toRows)
private def box5674_1_gram56_run0 : Option (Grid 12) := box5674_1_gram56_run0Rows.map Grid.ofRows
private theorem box5674_1_gram56_run0_eq : (box5674_1_gram55_left.bind (run row5674Orientation.signs 7 0xb430b07371634391b79676939173)) = box5674_1_gram56_run0 := by decide +kernel

private theorem box5674_1_gram56_run : box5674_1_gram55_left.bind (run row5674Orientation.signs 7 0xb430b07371634391b79676939173) = box5674_1_gram56_run0 :=
  box5674_1_gram56_run0_eq

private def box5674_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram56_run0 0 0 1 9 (74705566127516) false).map Grid.toRows)
private def box5674_1_gram56_left : Option (Grid 12) := box5674_1_gram56_leftRows.map Grid.ofRows
private theorem box5674_1_gram56_left_eq : splitChild? row5674Orientation.signs box5674_1_gram56_run0 0 0 1 9 (74705566127516) false = box5674_1_gram56_left := by decide +kernel

private def box5674_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram56_run0 0 0 1 9 (74705566127516) true).map Grid.toRows)
private def box5674_1_gram56_right : Option (Grid 12) := box5674_1_gram56_rightRows.map Grid.ofRows
private theorem box5674_1_gram56_right_eq : splitChild? row5674Orientation.signs box5674_1_gram56_run0 0 0 1 9 (74705566127516) true = box5674_1_gram56_right := by decide +kernel

private def box5674_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram56_left.bind (run row5674Orientation.signs 8 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b9327490b43074b8b4324391429140919031))).map Grid.toRows)
private def box5674_1_gram57_run0 : Option (Grid 12) := box5674_1_gram57_run0Rows.map Grid.ofRows
private theorem box5674_1_gram57_run0_eq : (box5674_1_gram56_left.bind (run row5674Orientation.signs 8 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b9327490b43074b8b4324391429140919031)) = box5674_1_gram57_run0 := by decide +kernel

private def box5674_1_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram57_run0.bind (run row5674Orientation.signs 8 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b932))).map Grid.toRows)
private def box5674_1_gram57_run8 : Option (Grid 12) := box5674_1_gram57_run8Rows.map Grid.ofRows
private theorem box5674_1_gram57_run8_eq : (box5674_1_gram57_run0.bind (run row5674Orientation.signs 8 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b932)) = box5674_1_gram57_run8 := by decide +kernel

private def box5674_1_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram57_run8.bind (run row5674Orientation.signs 7 0x421021b6b184817440b3b062b432))).map Grid.toRows)
private def box5674_1_gram57_run16 : Option (Grid 12) := box5674_1_gram57_run16Rows.map Grid.ofRows
private theorem box5674_1_gram57_run16_eq : (box5674_1_gram57_run8.bind (run row5674Orientation.signs 7 0x421021b6b184817440b3b062b432)) = box5674_1_gram57_run16 := by decide +kernel

private theorem box5674_1_gram57_run : box5674_1_gram56_left.bind (run row5674Orientation.signs 23 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b9327490b43074b8b4324391429140919031) = box5674_1_gram57_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b9327490b43074b8b4324391429140919031 box5674_1_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b932 box5674_1_gram57_run8_eq (box5674_1_gram57_run16_eq))

def box5674_1_gram57 : Tree 12 := .close 23 0x421021b6b184817440b3b062b432b261b23174b8b396b1848174b162b9327490b43074b8b4324391429140919031
private theorem box5674_1_gram57_checked : box5674_1_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram57_run (by decide +kernel)

private def box5674_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram56_right.bind (run row5674Orientation.signs 8 0x209442b340b3b243b062b430609742b3b243b4324391429140919031))).map Grid.toRows)
private def box5674_1_gram58_run0 : Option (Grid 12) := box5674_1_gram58_run0Rows.map Grid.ofRows
private theorem box5674_1_gram58_run0_eq : (box5674_1_gram56_right.bind (run row5674Orientation.signs 8 0x209442b340b3b243b062b430609742b3b243b4324391429140919031)) = box5674_1_gram58_run0 := by decide +kernel

private def box5674_1_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram58_run0.bind (run row5674Orientation.signs 6 0x209442b340b3b243b062b430))).map Grid.toRows)
private def box5674_1_gram58_run8 : Option (Grid 12) := box5674_1_gram58_run8Rows.map Grid.ofRows
private theorem box5674_1_gram58_run8_eq : (box5674_1_gram58_run0.bind (run row5674Orientation.signs 6 0x209442b340b3b243b062b430)) = box5674_1_gram58_run8 := by decide +kernel

private theorem box5674_1_gram58_run : box5674_1_gram56_right.bind (run row5674Orientation.signs 14 0x209442b340b3b243b062b430609742b3b243b4324391429140919031) = box5674_1_gram58_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x209442b340b3b243b062b430609742b3b243b4324391429140919031 box5674_1_gram58_run0_eq (box5674_1_gram58_run8_eq)

def box5674_1_gram58 : Tree 12 := .close 14 0x209442b340b3b243b062b430609742b3b243b4324391429140919031
private theorem box5674_1_gram58_checked : box5674_1_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram58_run (by decide +kernel)

def box5674_1_gram56 : Tree 12 := .split 7 0xb430b07371634391b79676939173 1 9 (74705566127516) box5674_1_gram57 box5674_1_gram58
private theorem box5674_1_gram56_checked : box5674_1_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram56_run box5674_1_gram56_left_eq box5674_1_gram56_right_eq box5674_1_gram57_checked box5674_1_gram58_checked

private def box5674_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram55_right.bind (run row5674Orientation.signs 8 0x74b0b487b7847490b4304097b07343914091749074b8b796769391739073b430))).map Grid.toRows)
private def box5674_1_gram59_run0 : Option (Grid 12) := box5674_1_gram59_run0Rows.map Grid.ofRows
private theorem box5674_1_gram59_run0_eq : (box5674_1_gram55_right.bind (run row5674Orientation.signs 8 0x74b0b487b7847490b4304097b07343914091749074b8b796769391739073b430)) = box5674_1_gram59_run0 := by decide +kernel

private def box5674_1_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram59_run0.bind (run row5674Orientation.signs 8 0x74b0b487b7847490b4304097b0734391))).map Grid.toRows)
private def box5674_1_gram59_run8 : Option (Grid 12) := box5674_1_gram59_run8Rows.map Grid.ofRows
private theorem box5674_1_gram59_run8_eq : (box5674_1_gram59_run0.bind (run row5674Orientation.signs 8 0x74b0b487b7847490b4304097b0734391)) = box5674_1_gram59_run8 := by decide +kernel

private theorem box5674_1_gram59_run : box5674_1_gram55_right.bind (run row5674Orientation.signs 16 0x74b0b487b7847490b4304097b07343914091749074b8b796769391739073b430) = box5674_1_gram59_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x74b0b487b7847490b4304097b07343914091749074b8b796769391739073b430 box5674_1_gram59_run0_eq (box5674_1_gram59_run8_eq)

def box5674_1_gram59 : Tree 12 := .close 16 0x74b0b487b7847490b4304097b07343914091749074b8b796769391739073b430
private theorem box5674_1_gram59_checked : box5674_1_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram59_run (by decide +kernel)

def box5674_1_gram55 : Tree 12 := .split 20 0xb073b263b796b396b062b932b263b396b932b2634290b3967163b932439140917693b29391739063 7 9 (-86416036703996) box5674_1_gram56 box5674_1_gram59
private theorem box5674_1_gram55_checked : box5674_1_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram55_run box5674_1_gram55_left_eq box5674_1_gram55_right_eq box5674_1_gram56_checked box5674_1_gram59_checked

def box5674_1_gram53 : Tree 12 := .split 0 0x0 3 9 (-159724147014516) box5674_1_gram54 box5674_1_gram55
private theorem box5674_1_gram53_checked : box5674_1_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram53_run box5674_1_gram53_left_eq box5674_1_gram53_right_eq box5674_1_gram54_checked box5674_1_gram55_checked

def box5674_1_gram47 : Tree 12 := .split 0 0x0 1 9 (59612430392620) box5674_1_gram48 box5674_1_gram53
private theorem box5674_1_gram47_checked : box5674_1_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram47_run box5674_1_gram47_left_eq box5674_1_gram47_right_eq box5674_1_gram48_checked box5674_1_gram53_checked

private def box5674_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram46_right.bind (run row5674Orientation.signs 8 0x917690767693a17397635062a397609793767693976390639376769390737192))).map Grid.toRows)
private def box5674_1_gram60_run0 : Option (Grid 12) := box5674_1_gram60_run0Rows.map Grid.ofRows
private theorem box5674_1_gram60_run0_eq : (box5674_1_gram46_right.bind (run row5674Orientation.signs 8 0x917690767693a17397635062a397609793767693976390639376769390737192)) = box5674_1_gram60_run0 := by decide +kernel

private def box5674_1_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram60_run0.bind (run row5674Orientation.signs 8 0x917690767693a17397635062a3976097))).map Grid.toRows)
private def box5674_1_gram60_run8 : Option (Grid 12) := box5674_1_gram60_run8Rows.map Grid.ofRows
private theorem box5674_1_gram60_run8_eq : (box5674_1_gram60_run0.bind (run row5674Orientation.signs 8 0x917690767693a17397635062a3976097)) = box5674_1_gram60_run8 := by decide +kernel

private theorem box5674_1_gram60_run : box5674_1_gram46_right.bind (run row5674Orientation.signs 16 0x917690767693a17397635062a397609793767693976390639376769390737192) = box5674_1_gram60_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x917690767693a17397635062a397609793767693976390639376769390737192 box5674_1_gram60_run0_eq (box5674_1_gram60_run8_eq)

private def box5674_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram60_run8 0 0 1 9 (63482018277999) false).map Grid.toRows)
private def box5674_1_gram60_left : Option (Grid 12) := box5674_1_gram60_leftRows.map Grid.ofRows
private theorem box5674_1_gram60_left_eq : splitChild? row5674Orientation.signs box5674_1_gram60_run8 0 0 1 9 (63482018277999) false = box5674_1_gram60_left := by decide +kernel

private def box5674_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram60_run8 0 0 1 9 (63482018277999) true).map Grid.toRows)
private def box5674_1_gram60_right : Option (Grid 12) := box5674_1_gram60_rightRows.map Grid.ofRows
private theorem box5674_1_gram60_right_eq : splitChild? row5674Orientation.signs box5674_1_gram60_run8 0 0 1 9 (63482018277999) true = box5674_1_gram60_right := by decide +kernel

private def box5674_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram60_left.bind (run row5674Orientation.signs 8 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190))).map Grid.toRows)
private def box5674_1_gram61_run0 : Option (Grid 12) := box5674_1_gram61_run0Rows.map Grid.ofRows
private theorem box5674_1_gram61_run0_eq : (box5674_1_gram60_left.bind (run row5674Orientation.signs 8 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190)) = box5674_1_gram61_run0 := by decide +kernel

private def box5674_1_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram61_run0.bind (run row5674Orientation.signs 8 0x972072a5a29595a29572a291926175907290219061977196))).map Grid.toRows)
private def box5674_1_gram61_run8 : Option (Grid 12) := box5674_1_gram61_run8Rows.map Grid.ofRows
private theorem box5674_1_gram61_run8_eq : (box5674_1_gram61_run0.bind (run row5674Orientation.signs 8 0x972072a5a29595a29572a291926175907290219061977196)) = box5674_1_gram61_run8 := by decide +kernel

private def box5674_1_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram61_run8.bind (run row5674Orientation.signs 4 0x972072a5a29595a2))).map Grid.toRows)
private def box5674_1_gram61_run16 : Option (Grid 12) := box5674_1_gram61_run16Rows.map Grid.ofRows
private theorem box5674_1_gram61_run16_eq : (box5674_1_gram61_run8.bind (run row5674Orientation.signs 4 0x972072a5a29595a2)) = box5674_1_gram61_run16 := by decide +kernel

private theorem box5674_1_gram61_run : box5674_1_gram60_left.bind (run row5674Orientation.signs 20 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190) = box5674_1_gram61_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190 box5674_1_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x972072a5a29595a29572a291926175907290219061977196 box5674_1_gram61_run8_eq (box5674_1_gram61_run16_eq))

def box5674_1_gram61 : Tree 12 := .close 20 0x972072a5a29595a29572a29192617590729021906197719691769076607395a27691a29192612190
private theorem box5674_1_gram61_checked : box5674_1_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram61_run (by decide +kernel)

private def box5674_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram60_right.bind (run row5674Orientation.signs 8 0xb062b276b063649242917290429042106097b7967693b932439140919321))).map Grid.toRows)
private def box5674_1_gram62_run0 : Option (Grid 12) := box5674_1_gram62_run0Rows.map Grid.ofRows
private theorem box5674_1_gram62_run0_eq : (box5674_1_gram60_right.bind (run row5674Orientation.signs 8 0xb062b276b063649242917290429042106097b7967693b932439140919321)) = box5674_1_gram62_run0 := by decide +kernel

private def box5674_1_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram62_run0.bind (run row5674Orientation.signs 7 0xb062b276b0636492429172904290))).map Grid.toRows)
private def box5674_1_gram62_run8 : Option (Grid 12) := box5674_1_gram62_run8Rows.map Grid.ofRows
private theorem box5674_1_gram62_run8_eq : (box5674_1_gram62_run0.bind (run row5674Orientation.signs 7 0xb062b276b0636492429172904290)) = box5674_1_gram62_run8 := by decide +kernel

private theorem box5674_1_gram62_run : box5674_1_gram60_right.bind (run row5674Orientation.signs 15 0xb062b276b063649242917290429042106097b7967693b932439140919321) = box5674_1_gram62_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xb062b276b063649242917290429042106097b7967693b932439140919321 box5674_1_gram62_run0_eq (box5674_1_gram62_run8_eq)

private def box5674_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram62_run8 0 0 3 9 (-158001824778299) false).map Grid.toRows)
private def box5674_1_gram62_left : Option (Grid 12) := box5674_1_gram62_leftRows.map Grid.ofRows
private theorem box5674_1_gram62_left_eq : splitChild? row5674Orientation.signs box5674_1_gram62_run8 0 0 3 9 (-158001824778299) false = box5674_1_gram62_left := by decide +kernel

private def box5674_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram62_run8 0 0 3 9 (-158001824778299) true).map Grid.toRows)
private def box5674_1_gram62_right : Option (Grid 12) := box5674_1_gram62_rightRows.map Grid.ofRows
private theorem box5674_1_gram62_right_eq : splitChild? row5674Orientation.signs box5674_1_gram62_run8 0 0 3 9 (-158001824778299) true = box5674_1_gram62_right := by decide +kernel

private def box5674_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram62_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_1_gram63_run0 : Option (Grid 12) := box5674_1_gram63_run0Rows.map Grid.ofRows
private theorem box5674_1_gram63_run0_eq : (box5674_1_gram62_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_1_gram63_run0 := by decide +kernel

private theorem box5674_1_gram63_run : box5674_1_gram62_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_1_gram63_run0 :=
  box5674_1_gram63_run0_eq

def box5674_1_gram63 : Tree 12 := .close 1 0x9031
private theorem box5674_1_gram63_checked : box5674_1_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram63_run (by decide +kernel)

private def box5674_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram62_right.bind (run row5674Orientation.signs 8 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8b796b496b39690767693b2939763b932))).map Grid.toRows)
private def box5674_1_gram64_run0 : Option (Grid 12) := box5674_1_gram64_run0Rows.map Grid.ofRows
private theorem box5674_1_gram64_run0_eq : (box5674_1_gram62_right.bind (run row5674Orientation.signs 8 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8b796b496b39690767693b2939763b932)) = box5674_1_gram64_run0 := by decide +kernel

private def box5674_1_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram64_run0.bind (run row5674Orientation.signs 8 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8))).map Grid.toRows)
private def box5674_1_gram64_run8 : Option (Grid 12) := box5674_1_gram64_run8Rows.map Grid.ofRows
private theorem box5674_1_gram64_run8_eq : (box5674_1_gram64_run0.bind (run row5674Orientation.signs 8 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8)) = box5674_1_gram64_run8 := by decide +kernel

private def box5674_1_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram64_run8.bind (run row5674Orientation.signs 7 0xb7847490b740b43074b8b487b796))).map Grid.toRows)
private def box5674_1_gram64_run16 : Option (Grid 12) := box5674_1_gram64_run16Rows.map Grid.ofRows
private theorem box5674_1_gram64_run16_eq : (box5674_1_gram64_run8.bind (run row5674Orientation.signs 7 0xb7847490b740b43074b8b487b796)) = box5674_1_gram64_run16 := by decide +kernel

private theorem box5674_1_gram64_run : box5674_1_gram62_right.bind (run row5674Orientation.signs 23 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8b796b496b39690767693b2939763b932) = box5674_1_gram64_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8b796b496b39690767693b2939763b932 box5674_1_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 7 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8 box5674_1_gram64_run8_eq (box5674_1_gram64_run16_eq))

def box5674_1_gram64 : Tree 12 := .close 23 0xb7847490b740b43074b8b487b796b396b073b062b93240917490b43074b8b796b496b39690767693b2939763b932
private theorem box5674_1_gram64_checked : box5674_1_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram62_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram64_run (by decide +kernel)

def box5674_1_gram62 : Tree 12 := .split 15 0xb062b276b063649242917290429042106097b7967693b932439140919321 3 9 (-158001824778299) box5674_1_gram63 box5674_1_gram64
private theorem box5674_1_gram62_checked : box5674_1_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram60_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram62_run box5674_1_gram62_left_eq box5674_1_gram62_right_eq box5674_1_gram63_checked box5674_1_gram64_checked

def box5674_1_gram60 : Tree 12 := .split 16 0x917690767693a17397635062a397609793767693976390639376769390737192 1 9 (63482018277999) box5674_1_gram61 box5674_1_gram62
private theorem box5674_1_gram60_checked : box5674_1_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram60_run box5674_1_gram60_left_eq box5674_1_gram60_right_eq box5674_1_gram61_checked box5674_1_gram62_checked

def box5674_1_gram46 : Tree 12 := .split 1 0x9073 7 9 (-63228328816982) box5674_1_gram47 box5674_1_gram60
private theorem box5674_1_gram46_checked : box5674_1_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram46_run box5674_1_gram46_left_eq box5674_1_gram46_right_eq box5674_1_gram47_checked box5674_1_gram60_checked

private def box5674_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram45_right.bind (run row5674Orientation.signs 8 0x532032105062913260322130321021303296))).map Grid.toRows)
private def box5674_1_gram65_run0 : Option (Grid 12) := box5674_1_gram65_run0Rows.map Grid.ofRows
private theorem box5674_1_gram65_run0_eq : (box5674_1_gram45_right.bind (run row5674Orientation.signs 8 0x532032105062913260322130321021303296)) = box5674_1_gram65_run0 := by decide +kernel

private def box5674_1_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram65_run0.bind (run row5674Orientation.signs 1 0x5320))).map Grid.toRows)
private def box5674_1_gram65_run8 : Option (Grid 12) := box5674_1_gram65_run8Rows.map Grid.ofRows
private theorem box5674_1_gram65_run8_eq : (box5674_1_gram65_run0.bind (run row5674Orientation.signs 1 0x5320)) = box5674_1_gram65_run8 := by decide +kernel

private theorem box5674_1_gram65_run : box5674_1_gram45_right.bind (run row5674Orientation.signs 9 0x532032105062913260322130321021303296) = box5674_1_gram65_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x532032105062913260322130321021303296 box5674_1_gram65_run0_eq (box5674_1_gram65_run8_eq)

private def box5674_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_run8 0 0 7 9 (-62142239410325) false).map Grid.toRows)
private def box5674_1_gram65_left : Option (Grid 12) := box5674_1_gram65_leftRows.map Grid.ofRows
private theorem box5674_1_gram65_left_eq : splitChild? row5674Orientation.signs box5674_1_gram65_run8 0 0 7 9 (-62142239410325) false = box5674_1_gram65_left := by decide +kernel

private def box5674_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_run8 0 0 7 9 (-62142239410325) true).map Grid.toRows)
private def box5674_1_gram65_right : Option (Grid 12) := box5674_1_gram65_rightRows.map Grid.ofRows
private theorem box5674_1_gram65_right_eq : splitChild? row5674Orientation.signs box5674_1_gram65_run8 0 0 7 9 (-62142239410325) true = box5674_1_gram65_right := by decide +kernel

private theorem box5674_1_gram66_run : box5674_1_gram65_left.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram65_left :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram65_left

private def box5674_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_left 0 0 1 9 (69972326874418) false).map Grid.toRows)
private def box5674_1_gram66_left : Option (Grid 12) := box5674_1_gram66_leftRows.map Grid.ofRows
private theorem box5674_1_gram66_left_eq : splitChild? row5674Orientation.signs box5674_1_gram65_left 0 0 1 9 (69972326874418) false = box5674_1_gram66_left := by decide +kernel

private def box5674_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_left 0 0 1 9 (69972326874418) true).map Grid.toRows)
private def box5674_1_gram66_right : Option (Grid 12) := box5674_1_gram66_rightRows.map Grid.ofRows
private theorem box5674_1_gram66_right_eq : splitChild? row5674Orientation.signs box5674_1_gram65_left 0 0 1 9 (69972326874418) true = box5674_1_gram66_right := by decide +kernel

private def box5674_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram66_left.bind (run row5674Orientation.signs 8 0x72a5a295729393217590321095b6a2939063b932603232919261903193212130a397b29391739063719232919321))).map Grid.toRows)
private def box5674_1_gram67_run0 : Option (Grid 12) := box5674_1_gram67_run0Rows.map Grid.ofRows
private theorem box5674_1_gram67_run0_eq : (box5674_1_gram66_left.bind (run row5674Orientation.signs 8 0x72a5a295729393217590321095b6a2939063b932603232919261903193212130a397b29391739063719232919321)) = box5674_1_gram67_run0 := by decide +kernel

private def box5674_1_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram67_run0.bind (run row5674Orientation.signs 8 0x72a5a295729393217590321095b6a2939063b93260323291926190319321))).map Grid.toRows)
private def box5674_1_gram67_run8 : Option (Grid 12) := box5674_1_gram67_run8Rows.map Grid.ofRows
private theorem box5674_1_gram67_run8_eq : (box5674_1_gram67_run0.bind (run row5674Orientation.signs 8 0x72a5a295729393217590321095b6a2939063b93260323291926190319321)) = box5674_1_gram67_run8 := by decide +kernel

private def box5674_1_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram67_run8.bind (run row5674Orientation.signs 7 0x72a5a295729393217590321095b6))).map Grid.toRows)
private def box5674_1_gram67_run16 : Option (Grid 12) := box5674_1_gram67_run16Rows.map Grid.ofRows
private theorem box5674_1_gram67_run16_eq : (box5674_1_gram67_run8.bind (run row5674Orientation.signs 7 0x72a5a295729393217590321095b6)) = box5674_1_gram67_run16 := by decide +kernel

private theorem box5674_1_gram67_run : box5674_1_gram66_left.bind (run row5674Orientation.signs 23 0x72a5a295729393217590321095b6a2939063b932603232919261903193212130a397b29391739063719232919321) = box5674_1_gram67_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x72a5a295729393217590321095b6a2939063b932603232919261903193212130a397b29391739063719232919321 box5674_1_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a295729393217590321095b6a2939063b93260323291926190319321 box5674_1_gram67_run8_eq (box5674_1_gram67_run16_eq))

def box5674_1_gram67 : Tree 12 := .close 23 0x72a5a295729393217590321095b6a2939063b932603232919261903193212130a397b29391739063719232919321
private theorem box5674_1_gram67_checked : box5674_1_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram66_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram67_run (by decide +kernel)

private def box5674_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram66_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_1_gram68_run0 : Option (Grid 12) := box5674_1_gram68_run0Rows.map Grid.ofRows
private theorem box5674_1_gram68_run0_eq : (box5674_1_gram66_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_1_gram68_run0 := by decide +kernel

private theorem box5674_1_gram68_run : box5674_1_gram66_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_1_gram68_run0 :=
  box5674_1_gram68_run0_eq

private def box5674_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram68_run0 0 0 3 9 (-100890439905469) false).map Grid.toRows)
private def box5674_1_gram68_left : Option (Grid 12) := box5674_1_gram68_leftRows.map Grid.ofRows
private theorem box5674_1_gram68_left_eq : splitChild? row5674Orientation.signs box5674_1_gram68_run0 0 0 3 9 (-100890439905469) false = box5674_1_gram68_left := by decide +kernel

private def box5674_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram68_run0 0 0 3 9 (-100890439905469) true).map Grid.toRows)
private def box5674_1_gram68_right : Option (Grid 12) := box5674_1_gram68_rightRows.map Grid.ofRows
private theorem box5674_1_gram68_right_eq : splitChild? row5674Orientation.signs box5674_1_gram68_run0 0 0 3 9 (-100890439905469) true = box5674_1_gram68_right := by decide +kernel

private def box5674_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram68_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b29390634391))).map Grid.toRows)
private def box5674_1_gram69_run0 : Option (Grid 12) := box5674_1_gram69_run0Rows.map Grid.ofRows
private theorem box5674_1_gram69_run0_eq : (box5674_1_gram68_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b29390634391)) = box5674_1_gram69_run0 := by decide +kernel

private def box5674_1_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram69_run0.bind (run row5674Orientation.signs 3 0x312021b6b194))).map Grid.toRows)
private def box5674_1_gram69_run8 : Option (Grid 12) := box5674_1_gram69_run8Rows.map Grid.ofRows
private theorem box5674_1_gram69_run8_eq : (box5674_1_gram69_run0.bind (run row5674Orientation.signs 3 0x312021b6b194)) = box5674_1_gram69_run8 := by decide +kernel

private theorem box5674_1_gram69_run : box5674_1_gram68_left.bind (run row5674Orientation.signs 11 0x312021b6b194b430b396b062b9324091b29390634391) = box5674_1_gram69_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x312021b6b194b430b396b062b9324091b29390634391 box5674_1_gram69_run0_eq (box5674_1_gram69_run8_eq)

def box5674_1_gram69 : Tree 12 := .close 11 0x312021b6b194b430b396b062b9324091b29390634391
private theorem box5674_1_gram69_checked : box5674_1_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram69_run (by decide +kernel)

private def box5674_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram68_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b29321759053a7a39795b63296b29392639063b932))).map Grid.toRows)
private def box5674_1_gram70_run0 : Option (Grid 12) := box5674_1_gram70_run0Rows.map Grid.ofRows
private theorem box5674_1_gram70_run0_eq : (box5674_1_gram68_right.bind (run row5674Orientation.signs 8 0x72a57593a293729353b29321759053a7a39795b63296b29392639063b932)) = box5674_1_gram70_run0 := by decide +kernel

private def box5674_1_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram70_run0.bind (run row5674Orientation.signs 7 0x72a57593a293729353b293217590))).map Grid.toRows)
private def box5674_1_gram70_run8 : Option (Grid 12) := box5674_1_gram70_run8Rows.map Grid.ofRows
private theorem box5674_1_gram70_run8_eq : (box5674_1_gram70_run0.bind (run row5674Orientation.signs 7 0x72a57593a293729353b293217590)) = box5674_1_gram70_run8 := by decide +kernel

private theorem box5674_1_gram70_run : box5674_1_gram68_right.bind (run row5674Orientation.signs 15 0x72a57593a293729353b29321759053a7a39795b63296b29392639063b932) = box5674_1_gram70_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a57593a293729353b29321759053a7a39795b63296b29392639063b932 box5674_1_gram70_run0_eq (box5674_1_gram70_run8_eq)

def box5674_1_gram70 : Tree 12 := .close 15 0x72a57593a293729353b29321759053a7a39795b63296b29392639063b932
private theorem box5674_1_gram70_checked : box5674_1_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram70_run (by decide +kernel)

def box5674_1_gram68 : Tree 12 := .split 1 0x9321 3 9 (-100890439905469) box5674_1_gram69 box5674_1_gram70
private theorem box5674_1_gram68_checked : box5674_1_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram68_run box5674_1_gram68_left_eq box5674_1_gram68_right_eq box5674_1_gram69_checked box5674_1_gram70_checked

def box5674_1_gram66 : Tree 12 := .split 0 0x0 1 9 (69972326874418) box5674_1_gram67 box5674_1_gram68
private theorem box5674_1_gram66_checked : box5674_1_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram65_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram66_run box5674_1_gram66_left_eq box5674_1_gram66_right_eq box5674_1_gram67_checked box5674_1_gram68_checked

private theorem box5674_1_gram71_run : box5674_1_gram65_right.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram65_right :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram65_right

private def box5674_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_right 0 0 1 9 (69972326874418) false).map Grid.toRows)
private def box5674_1_gram71_left : Option (Grid 12) := box5674_1_gram71_leftRows.map Grid.ofRows
private theorem box5674_1_gram71_left_eq : splitChild? row5674Orientation.signs box5674_1_gram65_right 0 0 1 9 (69972326874418) false = box5674_1_gram71_left := by decide +kernel

private def box5674_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram65_right 0 0 1 9 (69972326874418) true).map Grid.toRows)
private def box5674_1_gram71_right : Option (Grid 12) := box5674_1_gram71_rightRows.map Grid.ofRows
private theorem box5674_1_gram71_right_eq : splitChild? row5674Orientation.signs box5674_1_gram65_right 0 0 1 9 (69972326874418) true = box5674_1_gram71_right := by decide +kernel

private def box5674_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram71_left.bind (run row5674Orientation.signs 8 0x72a5a295a291729175902130321095b6a173b9323291926190312130a397b293917390739063719232919321))).map Grid.toRows)
private def box5674_1_gram72_run0 : Option (Grid 12) := box5674_1_gram72_run0Rows.map Grid.ofRows
private theorem box5674_1_gram72_run0_eq : (box5674_1_gram71_left.bind (run row5674Orientation.signs 8 0x72a5a295a291729175902130321095b6a173b9323291926190312130a397b293917390739063719232919321)) = box5674_1_gram72_run0 := by decide +kernel

private def box5674_1_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram72_run0.bind (run row5674Orientation.signs 8 0x72a5a295a291729175902130321095b6a173b9323291926190312130))).map Grid.toRows)
private def box5674_1_gram72_run8 : Option (Grid 12) := box5674_1_gram72_run8Rows.map Grid.ofRows
private theorem box5674_1_gram72_run8_eq : (box5674_1_gram72_run0.bind (run row5674Orientation.signs 8 0x72a5a295a291729175902130321095b6a173b9323291926190312130)) = box5674_1_gram72_run8 := by decide +kernel

private def box5674_1_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram72_run8.bind (run row5674Orientation.signs 6 0x72a5a295a291729175902130))).map Grid.toRows)
private def box5674_1_gram72_run16 : Option (Grid 12) := box5674_1_gram72_run16Rows.map Grid.ofRows
private theorem box5674_1_gram72_run16_eq : (box5674_1_gram72_run8.bind (run row5674Orientation.signs 6 0x72a5a295a291729175902130)) = box5674_1_gram72_run16 := by decide +kernel

private theorem box5674_1_gram72_run : box5674_1_gram71_left.bind (run row5674Orientation.signs 22 0x72a5a295a291729175902130321095b6a173b9323291926190312130a397b293917390739063719232919321) = box5674_1_gram72_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x72a5a295a291729175902130321095b6a173b9323291926190312130a397b293917390739063719232919321 box5674_1_gram72_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a295a291729175902130321095b6a173b9323291926190312130 box5674_1_gram72_run8_eq (box5674_1_gram72_run16_eq))

def box5674_1_gram72 : Tree 12 := .close 22 0x72a5a295a291729175902130321095b6a173b9323291926190312130a397b293917390739063719232919321
private theorem box5674_1_gram72_checked : box5674_1_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram72_run (by decide +kernel)

private def box5674_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram71_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_1_gram73_run0 : Option (Grid 12) := box5674_1_gram73_run0Rows.map Grid.ofRows
private theorem box5674_1_gram73_run0_eq : (box5674_1_gram71_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_1_gram73_run0 := by decide +kernel

private theorem box5674_1_gram73_run : box5674_1_gram71_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_1_gram73_run0 :=
  box5674_1_gram73_run0_eq

private def box5674_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram73_run0 0 0 3 9 (-100890439905469) false).map Grid.toRows)
private def box5674_1_gram73_left : Option (Grid 12) := box5674_1_gram73_leftRows.map Grid.ofRows
private theorem box5674_1_gram73_left_eq : splitChild? row5674Orientation.signs box5674_1_gram73_run0 0 0 3 9 (-100890439905469) false = box5674_1_gram73_left := by decide +kernel

private def box5674_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram73_run0 0 0 3 9 (-100890439905469) true).map Grid.toRows)
private def box5674_1_gram73_right : Option (Grid 12) := box5674_1_gram73_rightRows.map Grid.ofRows
private theorem box5674_1_gram73_right_eq : splitChild? row5674Orientation.signs box5674_1_gram73_run0 0 0 3 9 (-100890439905469) true = box5674_1_gram73_right := by decide +kernel

private def box5674_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram73_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b29390634391))).map Grid.toRows)
private def box5674_1_gram74_run0 : Option (Grid 12) := box5674_1_gram74_run0Rows.map Grid.ofRows
private theorem box5674_1_gram74_run0_eq : (box5674_1_gram73_left.bind (run row5674Orientation.signs 8 0x312021b6b194b430b396b062b9324091b29390634391)) = box5674_1_gram74_run0 := by decide +kernel

private def box5674_1_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram74_run0.bind (run row5674Orientation.signs 3 0x312021b6b194))).map Grid.toRows)
private def box5674_1_gram74_run8 : Option (Grid 12) := box5674_1_gram74_run8Rows.map Grid.ofRows
private theorem box5674_1_gram74_run8_eq : (box5674_1_gram74_run0.bind (run row5674Orientation.signs 3 0x312021b6b194)) = box5674_1_gram74_run8 := by decide +kernel

private theorem box5674_1_gram74_run : box5674_1_gram73_left.bind (run row5674Orientation.signs 11 0x312021b6b194b430b396b062b9324091b29390634391) = box5674_1_gram74_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x312021b6b194b430b396b062b9324091b29390634391 box5674_1_gram74_run0_eq (box5674_1_gram74_run8_eq)

def box5674_1_gram74 : Tree 12 := .close 11 0x312021b6b194b430b396b062b9324091b29390634391
private theorem box5674_1_gram74_checked : box5674_1_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram74_run (by decide +kernel)

private def box5674_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram73_right.bind (run row5674Orientation.signs 8 0xb194b162b9329132b4302130b396b2939263b062b93260324391409193213296b29392639063))).map Grid.toRows)
private def box5674_1_gram75_run0 : Option (Grid 12) := box5674_1_gram75_run0Rows.map Grid.ofRows
private theorem box5674_1_gram75_run0_eq : (box5674_1_gram73_right.bind (run row5674Orientation.signs 8 0xb194b162b9329132b4302130b396b2939263b062b93260324391409193213296b29392639063)) = box5674_1_gram75_run0 := by decide +kernel

private def box5674_1_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram75_run0.bind (run row5674Orientation.signs 8 0xb194b162b9329132b4302130b396b2939263b062b932))).map Grid.toRows)
private def box5674_1_gram75_run8 : Option (Grid 12) := box5674_1_gram75_run8Rows.map Grid.ofRows
private theorem box5674_1_gram75_run8_eq : (box5674_1_gram75_run0.bind (run row5674Orientation.signs 8 0xb194b162b9329132b4302130b396b2939263b062b932)) = box5674_1_gram75_run8 := by decide +kernel

private def box5674_1_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram75_run8.bind (run row5674Orientation.signs 3 0xb194b162b932))).map Grid.toRows)
private def box5674_1_gram75_run16 : Option (Grid 12) := box5674_1_gram75_run16Rows.map Grid.ofRows
private theorem box5674_1_gram75_run16_eq : (box5674_1_gram75_run8.bind (run row5674Orientation.signs 3 0xb194b162b932)) = box5674_1_gram75_run16 := by decide +kernel

private theorem box5674_1_gram75_run : box5674_1_gram73_right.bind (run row5674Orientation.signs 19 0xb194b162b9329132b4302130b396b2939263b062b93260324391409193213296b29392639063) = box5674_1_gram75_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb194b162b9329132b4302130b396b2939263b062b93260324391409193213296b29392639063 box5674_1_gram75_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb194b162b9329132b4302130b396b2939263b062b932 box5674_1_gram75_run8_eq (box5674_1_gram75_run16_eq))

def box5674_1_gram75 : Tree 12 := .close 19 0xb194b162b9329132b4302130b396b2939263b062b93260324391409193213296b29392639063
private theorem box5674_1_gram75_checked : box5674_1_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram75_run (by decide +kernel)

def box5674_1_gram73 : Tree 12 := .split 1 0x9321 3 9 (-100890439905469) box5674_1_gram74 box5674_1_gram75
private theorem box5674_1_gram73_checked : box5674_1_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram73_run box5674_1_gram73_left_eq box5674_1_gram73_right_eq box5674_1_gram74_checked box5674_1_gram75_checked

def box5674_1_gram71 : Tree 12 := .split 0 0x0 1 9 (69972326874418) box5674_1_gram72 box5674_1_gram73
private theorem box5674_1_gram71_checked : box5674_1_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram65_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram71_run box5674_1_gram71_left_eq box5674_1_gram71_right_eq box5674_1_gram72_checked box5674_1_gram73_checked

def box5674_1_gram65 : Tree 12 := .split 9 0x532032105062913260322130321021303296 7 9 (-62142239410325) box5674_1_gram66 box5674_1_gram71
private theorem box5674_1_gram65_checked : box5674_1_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram65_run box5674_1_gram65_left_eq box5674_1_gram65_right_eq box5674_1_gram66_checked box5674_1_gram71_checked

def box5674_1_gram45 : Tree 12 := .split 0 0x0 3 9 (-130982063412074) box5674_1_gram46 box5674_1_gram65
private theorem box5674_1_gram45_checked : box5674_1_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram45_run box5674_1_gram45_left_eq box5674_1_gram45_right_eq box5674_1_gram46_checked box5674_1_gram65_checked

private theorem box5674_1_gram76_run : box5674_1_gram44_right.bind (run row5674Orientation.signs 0 0x0) = box5674_1_gram44_right :=
  run_from_zero row5674Orientation.signs 0 box5674_1_gram44_right

private def box5674_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_right 0 0 3 9 (-100705256340304) false).map Grid.toRows)
private def box5674_1_gram76_left : Option (Grid 12) := box5674_1_gram76_leftRows.map Grid.ofRows
private theorem box5674_1_gram76_left_eq : splitChild? row5674Orientation.signs box5674_1_gram44_right 0 0 3 9 (-100705256340304) false = box5674_1_gram76_left := by decide +kernel

private def box5674_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram44_right 0 0 3 9 (-100705256340304) true).map Grid.toRows)
private def box5674_1_gram76_right : Option (Grid 12) := box5674_1_gram76_rightRows.map Grid.ofRows
private theorem box5674_1_gram76_right_eq : splitChild? row5674Orientation.signs box5674_1_gram44_right 0 0 3 9 (-100705256340304) true = box5674_1_gram76_right := by decide +kernel

private def box5674_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram76_left.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b293719391739063932121303210329693212130321032969321213042103296917393219132))).map Grid.toRows)
private def box5674_1_gram77_run0 : Option (Grid 12) := box5674_1_gram77_run0Rows.map Grid.ofRows
private theorem box5674_1_gram77_run0_eq : (box5674_1_gram76_left.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b293719391739063932121303210329693212130321032969321213042103296917393219132)) = box5674_1_gram77_run0 := by decide +kernel

private def box5674_1_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run0.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b2937193917390639321213032103296932121303210))).map Grid.toRows)
private def box5674_1_gram77_run8 : Option (Grid 12) := box5674_1_gram77_run8Rows.map Grid.ofRows
private theorem box5674_1_gram77_run8_eq : (box5674_1_gram77_run0.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b2937193917390639321213032103296932121303210)) = box5674_1_gram77_run8 := by decide +kernel

private def box5674_1_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run8.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b29371939173))).map Grid.toRows)
private def box5674_1_gram77_run16 : Option (Grid 12) := box5674_1_gram77_run16Rows.map Grid.ofRows
private theorem box5674_1_gram77_run16_eq : (box5674_1_gram77_run8.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b29371939173)) = box5674_1_gram77_run16 := by decide +kernel

private def box5674_1_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run16.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b932932121303210329642919321213032103296932142902130321032964091))).map Grid.toRows)
private def box5674_1_gram77_run24 : Option (Grid 12) := box5674_1_gram77_run24Rows.map Grid.ofRows
private theorem box5674_1_gram77_run24_eq : (box5674_1_gram77_run16.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b932932121303210329642919321213032103296932142902130321032964091)) = box5674_1_gram77_run24 := by decide +kernel

private def box5674_1_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run24.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296429193212130))).map Grid.toRows)
private def box5674_1_gram77_run32 : Option (Grid 12) := box5674_1_gram77_run32Rows.map Grid.ofRows
private theorem box5674_1_gram77_run32_eq : (box5674_1_gram77_run24.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296429193212130)) = box5674_1_gram77_run32 := by decide +kernel

private def box5674_1_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run32.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162))).map Grid.toRows)
private def box5674_1_gram77_run40 : Option (Grid 12) := box5674_1_gram77_run40Rows.map Grid.ofRows
private theorem box5674_1_gram77_run40_eq : (box5674_1_gram77_run32.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162)) = box5674_1_gram77_run40 := by decide +kernel

private def box5674_1_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run40.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194))).map Grid.toRows)
private def box5674_1_gram77_run48 : Option (Grid 12) := box5674_1_gram77_run48Rows.map Grid.ofRows
private theorem box5674_1_gram77_run48_eq : (box5674_1_gram77_run40.bind (run row5674Orientation.signs 8 0x3296b1949173b932b2919321213032103296b194)) = box5674_1_gram77_run48 := by decide +kernel

private def box5674_1_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_run48.bind (run row5674Orientation.signs 2 0x3296b194))).map Grid.toRows)
private def box5674_1_gram77_run56 : Option (Grid 12) := box5674_1_gram77_run56Rows.map Grid.ofRows
private theorem box5674_1_gram77_run56_eq : (box5674_1_gram77_run48.bind (run row5674Orientation.signs 2 0x3296b194)) = box5674_1_gram77_run56 := by decide +kernel

private theorem box5674_1_gram77_run : box5674_1_gram76_left.bind (run row5674Orientation.signs 58 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b293719391739063932121303210329693212130321032969321213042103296917393219132) = box5674_1_gram77_run56 :=
  run_from_eq row5674Orientation.signs 8 50 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b293719391739063932121303210329693212130321032969321213042103296917393219132 box5674_1_gram77_run0_eq (run_from_eq row5674Orientation.signs 8 42 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b2937193917390639321213032103296932121303210 box5674_1_gram77_run8_eq (run_from_eq row5674Orientation.signs 8 34 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b29371939173 box5674_1_gram77_run16_eq (run_from_eq row5674Orientation.signs 8 26 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b932932121303210329642919321213032103296932142902130321032964091 box5674_1_gram77_run24_eq (run_from_eq row5674Orientation.signs 8 18 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b9329321213032103296429193212130 box5674_1_gram77_run32_eq (run_from_eq row5674Orientation.signs 8 10 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162 box5674_1_gram77_run40_eq (run_from_eq row5674Orientation.signs 8 2 0x3296b1949173b932b2919321213032103296b194 box5674_1_gram77_run48_eq (box5674_1_gram77_run56_eq)))))))

private def box5674_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram77_run56 0 0 7 9 (-62142239410325) false).map Grid.toRows)
private def box5674_1_gram77_left : Option (Grid 12) := box5674_1_gram77_leftRows.map Grid.ofRows
private theorem box5674_1_gram77_left_eq : splitChild? row5674Orientation.signs box5674_1_gram77_run56 0 0 7 9 (-62142239410325) false = box5674_1_gram77_left := by decide +kernel

private def box5674_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram77_run56 0 0 7 9 (-62142239410325) true).map Grid.toRows)
private def box5674_1_gram77_right : Option (Grid 12) := box5674_1_gram77_rightRows.map Grid.ofRows
private theorem box5674_1_gram77_right_eq : splitChild? row5674Orientation.signs box5674_1_gram77_run56 0 0 7 9 (-62142239410325) true = box5674_1_gram77_right := by decide +kernel

private def box5674_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_left.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b19491736492b162b932b2914291932121303210))).map Grid.toRows)
private def box5674_1_gram78_run0 : Option (Grid 12) := box5674_1_gram78_run0Rows.map Grid.ofRows
private theorem box5674_1_gram78_run0_eq : (box5674_1_gram77_left.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b19491736492b162b932b2914291932121303210)) = box5674_1_gram78_run0 := by decide +kernel

private def box5674_1_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram78_run0.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1949173))).map Grid.toRows)
private def box5674_1_gram78_run8 : Option (Grid 12) := box5674_1_gram78_run8Rows.map Grid.ofRows
private theorem box5674_1_gram78_run8_eq : (box5674_1_gram78_run0.bind (run row5674Orientation.signs 8 0x21b6b194b94121303210b4963296b1949173)) = box5674_1_gram78_run8 := by decide +kernel

private def box5674_1_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram78_run8.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_1_gram78_run16 : Option (Grid 12) := box5674_1_gram78_run16Rows.map Grid.ofRows
private theorem box5674_1_gram78_run16_eq : (box5674_1_gram78_run8.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_1_gram78_run16 := by decide +kernel

private theorem box5674_1_gram78_run : box5674_1_gram77_left.bind (run row5674Orientation.signs 17 0x21b6b194b94121303210b4963296b19491736492b162b932b2914291932121303210) = box5674_1_gram78_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x21b6b194b94121303210b4963296b19491736492b162b932b2914291932121303210 box5674_1_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b194b94121303210b4963296b1949173 box5674_1_gram78_run8_eq (box5674_1_gram78_run16_eq))

def box5674_1_gram78 : Tree 12 := .close 17 0x21b6b194b94121303210b4963296b19491736492b162b932b2914291932121303210
private theorem box5674_1_gram78_checked : box5674_1_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram77_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram78_run (by decide +kernel)

private def box5674_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram77_right.bind (run row5674Orientation.signs 8 0x709670949074769340217490974074b8b796b49690767693b932b29142914021))).map Grid.toRows)
private def box5674_1_gram79_run0 : Option (Grid 12) := box5674_1_gram79_run0Rows.map Grid.ofRows
private theorem box5674_1_gram79_run0_eq : (box5674_1_gram77_right.bind (run row5674Orientation.signs 8 0x709670949074769340217490974074b8b796b49690767693b932b29142914021)) = box5674_1_gram79_run0 := by decide +kernel

private def box5674_1_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram79_run0.bind (run row5674Orientation.signs 8 0x709670949074769340217490974074b8))).map Grid.toRows)
private def box5674_1_gram79_run8 : Option (Grid 12) := box5674_1_gram79_run8Rows.map Grid.ofRows
private theorem box5674_1_gram79_run8_eq : (box5674_1_gram79_run0.bind (run row5674Orientation.signs 8 0x709670949074769340217490974074b8)) = box5674_1_gram79_run8 := by decide +kernel

private theorem box5674_1_gram79_run : box5674_1_gram77_right.bind (run row5674Orientation.signs 16 0x709670949074769340217490974074b8b796b49690767693b932b29142914021) = box5674_1_gram79_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x709670949074769340217490974074b8b796b49690767693b932b29142914021 box5674_1_gram79_run0_eq (box5674_1_gram79_run8_eq)

def box5674_1_gram79 : Tree 12 := .close 16 0x709670949074769340217490974074b8b796b49690767693b932b29142914021
private theorem box5674_1_gram79_checked : box5674_1_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram77_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram79_run (by decide +kernel)

def box5674_1_gram77 : Tree 12 := .split 58 0x3296b1949173b932b2919321213032103296b194932121303210b496329691736492b162b93293212130321032964291932121303210329693214290213032103296409190319321213032103296b293719391739063932121303210329693212130321032969321213042103296917393219132 7 9 (-62142239410325) box5674_1_gram78 box5674_1_gram79
private theorem box5674_1_gram77_checked : box5674_1_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram76_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram77_run box5674_1_gram77_left_eq box5674_1_gram77_right_eq box5674_1_gram78_checked box5674_1_gram79_checked

private def box5674_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram76_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b2939263906393629162613290326032409192612130321091629032902121303296))).map Grid.toRows)
private def box5674_1_gram80_run0 : Option (Grid 12) := box5674_1_gram80_run0Rows.map Grid.ofRows
private theorem box5674_1_gram80_run0_eq : (box5674_1_gram76_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b2939263906393629162613290326032409192612130321091629032902121303296)) = box5674_1_gram80_run0 := by decide +kernel

private def box5674_1_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram80_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b29392639063936291626132903260324091))).map Grid.toRows)
private def box5674_1_gram80_run8 : Option (Grid 12) := box5674_1_gram80_run8Rows.map Grid.ofRows
private theorem box5674_1_gram80_run8_eq : (box5674_1_gram80_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b29392639063936291626132903260324091)) = box5674_1_gram80_run8 := by decide +kernel

private def box5674_1_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram80_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b293))).map Grid.toRows)
private def box5674_1_gram80_run16 : Option (Grid 12) := box5674_1_gram80_run16Rows.map Grid.ofRows
private theorem box5674_1_gram80_run16_eq : (box5674_1_gram80_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b293)) = box5674_1_gram80_run16 := by decide +kernel

private def box5674_1_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram80_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062))).map Grid.toRows)
private def box5674_1_gram80_run24 : Option (Grid 12) := box5674_1_gram80_run24Rows.map Grid.ofRows
private theorem box5674_1_gram80_run24_eq : (box5674_1_gram80_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431043b940b9b496b396906364929362b062)) = box5674_1_gram80_run24 := by decide +kernel

private def box5674_1_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram80_run24.bind (run row5674Orientation.signs 4 0x94b0b940b4304310))).map Grid.toRows)
private def box5674_1_gram80_run32 : Option (Grid 12) := box5674_1_gram80_run32Rows.map Grid.ofRows
private theorem box5674_1_gram80_run32_eq : (box5674_1_gram80_run24.bind (run row5674Orientation.signs 4 0x94b0b940b4304310)) = box5674_1_gram80_run32 := by decide +kernel

private theorem box5674_1_gram80_run : box5674_1_gram76_right.bind (run row5674Orientation.signs 36 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b2939263906393629162613290326032409192612130321091629032902121303296) = box5674_1_gram80_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b2939263906393629162613290326032409192612130321091629032902121303296 box5674_1_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 20 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b29392639063936291626132903260324091 box5674_1_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 12 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b293 box5674_1_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 4 0x94b0b940b430431043b940b9b496b396906364929362b062 box5674_1_gram80_run24_eq (box5674_1_gram80_run32_eq))))

def box5674_1_gram80 : Tree 12 := .close 36 0x94b0b940b430431043b940b9b496b396906364929362b062b932903260324291409142903210b2939263906393629162613290326032409192612130321091629032902121303296
private theorem box5674_1_gram80_checked : box5674_1_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram80_run (by decide +kernel)

def box5674_1_gram76 : Tree 12 := .split 0 0x0 3 9 (-100705256340304) box5674_1_gram77 box5674_1_gram80
private theorem box5674_1_gram76_checked : box5674_1_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram76_run box5674_1_gram76_left_eq box5674_1_gram76_right_eq box5674_1_gram77_checked box5674_1_gram80_checked

def box5674_1_gram44 : Tree 12 := .split 12 0x603232103261723021303210326121303210326121303210 1 9 (104544126555601) box5674_1_gram45 box5674_1_gram76
theorem box5674_1_gram44_checked : box5674_1_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram44_run box5674_1_gram44_left_eq box5674_1_gram44_right_eq box5674_1_gram45_checked box5674_1_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

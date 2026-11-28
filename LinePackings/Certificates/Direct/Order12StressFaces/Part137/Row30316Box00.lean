module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30316_0_start : Option (Grid 12) := box30316_0_startRows.map Grid.ofRows
private theorem box30316_0_start_eq : (some (angleStart row30316Pattern row30316Cuts (203787883138514, 204157319045446))) = box30316_0_start := by decide +kernel

private def box30316_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_start.bind (run row30316Orientation.signs 5 0x85a6a26565a261a5a265))).map Grid.toRows)
private def box30316_0_gram0_run0 : Option (Grid 12) := box30316_0_gram0_run0Rows.map Grid.ofRows
private theorem box30316_0_gram0_run0_eq : (box30316_0_start.bind (run row30316Orientation.signs 5 0x85a6a26565a261a5a265)) = box30316_0_gram0_run0 := by decide +kernel

private theorem box30316_0_gram0_run : box30316_0_start.bind (run row30316Orientation.signs 5 0x85a6a26565a261a5a265) = box30316_0_gram0_run0 :=
  box30316_0_gram0_run0_eq

private def box30316_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram0_run0 0 0 8 9 (108883598559678) false).map Grid.toRows)
private def box30316_0_gram0_left : Option (Grid 12) := box30316_0_gram0_leftRows.map Grid.ofRows
private theorem box30316_0_gram0_left_eq : splitChild? row30316Orientation.signs box30316_0_gram0_run0 0 0 8 9 (108883598559678) false = box30316_0_gram0_left := by decide +kernel

private def box30316_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram0_run0 0 0 8 9 (108883598559678) true).map Grid.toRows)
private def box30316_0_gram0_right : Option (Grid 12) := box30316_0_gram0_rightRows.map Grid.ofRows
private theorem box30316_0_gram0_right_eq : splitChild? row30316Orientation.signs box30316_0_gram0_run0 0 0 8 9 (108883598559678) true = box30316_0_gram0_right := by decide +kernel

private theorem box30316_0_gram1_run : box30316_0_gram0_left.bind (run row30316Orientation.signs 0 0x0) = box30316_0_gram0_left :=
  run_from_zero row30316Orientation.signs 0 box30316_0_gram0_left

private def box30316_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram0_left 0 0 9 10 (112077310851298) false).map Grid.toRows)
private def box30316_0_gram1_left : Option (Grid 12) := box30316_0_gram1_leftRows.map Grid.ofRows
private theorem box30316_0_gram1_left_eq : splitChild? row30316Orientation.signs box30316_0_gram0_left 0 0 9 10 (112077310851298) false = box30316_0_gram1_left := by decide +kernel

private def box30316_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram0_left 0 0 9 10 (112077310851298) true).map Grid.toRows)
private def box30316_0_gram1_right : Option (Grid 12) := box30316_0_gram1_rightRows.map Grid.ofRows
private theorem box30316_0_gram1_right_eq : splitChild? row30316Orientation.signs box30316_0_gram0_left 0 0 9 10 (112077310851298) true = box30316_0_gram1_right := by decide +kernel

private def box30316_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram1_left.bind (run row30316Orientation.signs 30 0x60212130612032a961a921a992a5a195a26591a465a291a2a1923192603292a1a2913291a9213120321063a931a921a996a796a592a5a19591a491a2))).map Grid.toRows)
private def box30316_0_gram2_run0 : Option (Grid 12) := box30316_0_gram2_run0Rows.map Grid.ofRows
private theorem box30316_0_gram2_run0_eq : (box30316_0_gram1_left.bind (run row30316Orientation.signs 30 0x60212130612032a961a921a992a5a195a26591a465a291a2a1923192603292a1a2913291a9213120321063a931a921a996a796a592a5a19591a491a2)) = box30316_0_gram2_run0 := by decide +kernel

private theorem box30316_0_gram2_run : box30316_0_gram1_left.bind (run row30316Orientation.signs 30 0x60212130612032a961a921a992a5a195a26591a465a291a2a1923192603292a1a2913291a9213120321063a931a921a996a796a592a5a19591a491a2) = box30316_0_gram2_run0 :=
  box30316_0_gram2_run0_eq

def box30316_0_gram2 : Tree 12 := .close 30 0x60212130612032a961a921a992a5a195a26591a465a291a2a1923192603292a1a2913291a9213120321063a931a921a996a796a592a5a19591a491a2
private theorem box30316_0_gram2_checked : box30316_0_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30316_0_gram2_run (by decide +kernel)

private def box30316_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram1_right.bind (run row30316Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box30316_0_gram3_run0 : Option (Grid 12) := box30316_0_gram3_run0Rows.map Grid.ofRows
private theorem box30316_0_gram3_run0_eq : (box30316_0_gram1_right.bind (run row30316Orientation.signs 1 0x96ba)) = box30316_0_gram3_run0 := by decide +kernel

private theorem box30316_0_gram3_run : box30316_0_gram1_right.bind (run row30316Orientation.signs 1 0x96ba) = box30316_0_gram3_run0 :=
  box30316_0_gram3_run0_eq

private def box30316_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram3_run0 0 0 8 9 (61246738316794) false).map Grid.toRows)
private def box30316_0_gram3_left : Option (Grid 12) := box30316_0_gram3_leftRows.map Grid.ofRows
private theorem box30316_0_gram3_left_eq : splitChild? row30316Orientation.signs box30316_0_gram3_run0 0 0 8 9 (61246738316794) false = box30316_0_gram3_left := by decide +kernel

private def box30316_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram3_run0 0 0 8 9 (61246738316794) true).map Grid.toRows)
private def box30316_0_gram3_right : Option (Grid 12) := box30316_0_gram3_rightRows.map Grid.ofRows
private theorem box30316_0_gram3_right_eq : splitChild? row30316Orientation.signs box30316_0_gram3_run0 0 0 8 9 (61246738316794) true = box30316_0_gram3_right := by decide +kernel

private def box30316_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram3_left.bind (run row30316Orientation.signs 32 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293321065ba31ba21baba98b49898b4b1a4b194b293b498b39898b4b498a39893a7a9b498b4ba98b49898b44293b498a398829598b464b943b9b498))).map Grid.toRows)
private def box30316_0_gram4_run0 : Option (Grid 12) := box30316_0_gram4_run0Rows.map Grid.ofRows
private theorem box30316_0_gram4_run0_eq : (box30316_0_gram3_left.bind (run row30316Orientation.signs 32 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293321065ba31ba21baba98b49898b4b1a4b194b293b498b39898b4b498a39893a7a9b498b4ba98b49898b44293b498a398829598b464b943b9b498)) = box30316_0_gram4_run0 := by decide +kernel

private def box30316_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram4_run0.bind (run row30316Orientation.signs 10 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b4))).map Grid.toRows)
private def box30316_0_gram4_run32 : Option (Grid 12) := box30316_0_gram4_run32Rows.map Grid.ofRows
private theorem box30316_0_gram4_run32_eq : (box30316_0_gram4_run0.bind (run row30316Orientation.signs 10 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b4)) = box30316_0_gram4_run32 := by decide +kernel

private theorem box30316_0_gram4_run : box30316_0_gram3_left.bind (run row30316Orientation.signs 42 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293321065ba31ba21baba98b49898b4b1a4b194b293b498b39898b4b498a39893a7a9b498b4ba98b49898b44293b498a398829598b464b943b9b498) = box30316_0_gram4_run32 :=
  run_from_eq row30316Orientation.signs 32 10 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293321065ba31ba21baba98b49898b4b1a4b194b293b498b39898b4b498a39893a7a9b498b4ba98b49898b44293b498a398829598b464b943b9b498 box30316_0_gram4_run0_eq (box30316_0_gram4_run32_eq)

private def box30316_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram4_run32 0 0 9 10 (147557949767527) false).map Grid.toRows)
private def box30316_0_gram4_left : Option (Grid 12) := box30316_0_gram4_leftRows.map Grid.ofRows
private theorem box30316_0_gram4_left_eq : splitChild? row30316Orientation.signs box30316_0_gram4_run32 0 0 9 10 (147557949767527) false = box30316_0_gram4_left := by decide +kernel

private def box30316_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram4_run32 0 0 9 10 (147557949767527) true).map Grid.toRows)
private def box30316_0_gram4_right : Option (Grid 12) := box30316_0_gram4_rightRows.map Grid.ofRows
private theorem box30316_0_gram4_right_eq : splitChild? row30316Orientation.signs box30316_0_gram4_run32 0 0 9 10 (147557949767527) true = box30316_0_gram4_right := by decide +kernel

private def box30316_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram4_left.bind (run row30316Orientation.signs 32 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b1321031ba53a9ba98b398439893a753a7a26598b4b19421b3a29365a291a2a392321031ba21ba75a9ba98b498b39893a798b4b1a4b194b293a29391a2a39261523210))).map Grid.toRows)
private def box30316_0_gram5_run0 : Option (Grid 12) := box30316_0_gram5_run0Rows.map Grid.ofRows
private theorem box30316_0_gram5_run0_eq : (box30316_0_gram4_left.bind (run row30316Orientation.signs 32 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b1321031ba53a9ba98b398439893a753a7a26598b4b19421b3a29365a291a2a392321031ba21ba75a9ba98b498b39893a798b4b1a4b194b293a29391a2a39261523210)) = box30316_0_gram5_run0 := by decide +kernel

private def box30316_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram5_run0.bind (run row30316Orientation.signs 32 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b13210))).map Grid.toRows)
private def box30316_0_gram5_run32 : Option (Grid 12) := box30316_0_gram5_run32Rows.map Grid.ofRows
private theorem box30316_0_gram5_run32_eq : (box30316_0_gram5_run0.bind (run row30316Orientation.signs 32 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b13210)) = box30316_0_gram5_run32 := by decide +kernel

private def box30316_0_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram5_run32.bind (run row30316Orientation.signs 25 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a0738043))).map Grid.toRows)
private def box30316_0_gram5_run64 : Option (Grid 12) := box30316_0_gram5_run64Rows.map Grid.ofRows
private theorem box30316_0_gram5_run64_eq : (box30316_0_gram5_run32.bind (run row30316Orientation.signs 25 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a0738043)) = box30316_0_gram5_run64 := by decide +kernel

private theorem box30316_0_gram5_run : box30316_0_gram4_left.bind (run row30316Orientation.signs 89 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b1321031ba53a9ba98b398439893a753a7a26598b4b19421b3a29365a291a2a392321031ba21ba75a9ba98b498b39893a798b4b1a4b194b293a29391a2a39261523210) = box30316_0_gram5_run64 :=
  run_from_eq row30316Orientation.signs 32 57 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b1321031ba53a9ba98b398439893a753a7a26598b4b19421b3a29365a291a2a392321031ba21ba75a9ba98b498b39893a798b4b1a4b194b293a29391a2a39261523210 box30316_0_gram5_run0_eq (run_from_eq row30316Orientation.signs 32 25 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b13210 box30316_0_gram5_run32_eq (box30316_0_gram5_run64_eq))

def box30316_0_gram5 : Tree 12 := .close 89 0x90b4b094908490b3b0538043b062903250b160a140a14051504154baa195b26561a4a0b350b3b593b293b0834083a073804365a291a2a3925362b0627032603264a12130321064ba63ba21bab398439893a772b631b592a5b265a265b1a4b194b593b293a293408365a291a2a39253b1321031ba53a9ba98b398439893a753a7a26598b4b19421b3a29365a291a2a392321031ba21ba75a9ba98b498b39893a798b4b1a4b194b293a29391a2a39261523210
private theorem box30316_0_gram5_checked : box30316_0_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_0_gram5_run (by decide +kernel)

private def box30316_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram4_right.bind (run row30316Orientation.signs 23 0x6042603242a1405150212130321064ba54ba63ba42ba31ba21baba98a4984298a195b1a491a4ba94b29382933210))).map Grid.toRows)
private def box30316_0_gram6_run0 : Option (Grid 12) := box30316_0_gram6_run0Rows.map Grid.ofRows
private theorem box30316_0_gram6_run0_eq : (box30316_0_gram4_right.bind (run row30316Orientation.signs 23 0x6042603242a1405150212130321064ba54ba63ba42ba31ba21baba98a4984298a195b1a491a4ba94b29382933210)) = box30316_0_gram6_run0 := by decide +kernel

private theorem box30316_0_gram6_run : box30316_0_gram4_right.bind (run row30316Orientation.signs 23 0x6042603242a1405150212130321064ba54ba63ba42ba31ba21baba98a4984298a195b1a491a4ba94b29382933210) = box30316_0_gram6_run0 :=
  box30316_0_gram6_run0_eq

def box30316_0_gram6 : Tree 12 := .close 23 0x6042603242a1405150212130321064ba54ba63ba42ba31ba21baba98a4984298a195b1a491a4ba94b29382933210
private theorem box30316_0_gram6_checked : box30316_0_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_0_gram6_run (by decide +kernel)

def box30316_0_gram4 : Tree 12 := .split 42 0x31ba21baba98b498b39893a7a2b5b2a5a265a9b498b4b1a4b293321065ba31ba21baba98b49898b4b1a4b194b293b498b39898b4b498a39893a7a9b498b4ba98b49898b44293b498a398829598b464b943b9b498 9 10 (147557949767527) box30316_0_gram5 box30316_0_gram6
private theorem box30316_0_gram4_checked : box30316_0_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30316_0_gram4_run box30316_0_gram4_left_eq box30316_0_gram4_right_eq box30316_0_gram5_checked box30316_0_gram6_checked

private def box30316_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram3_right.bind (run row30316Orientation.signs 1 0xa398))).map Grid.toRows)
private def box30316_0_gram7_run0 : Option (Grid 12) := box30316_0_gram7_run0Rows.map Grid.ofRows
private theorem box30316_0_gram7_run0_eq : (box30316_0_gram3_right.bind (run row30316Orientation.signs 1 0xa398)) = box30316_0_gram7_run0 := by decide +kernel

private theorem box30316_0_gram7_run : box30316_0_gram3_right.bind (run row30316Orientation.signs 1 0xa398) = box30316_0_gram7_run0 :=
  box30316_0_gram7_run0_eq

private def box30316_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram7_run0 0 0 9 10 (150168814464292) false).map Grid.toRows)
private def box30316_0_gram7_left : Option (Grid 12) := box30316_0_gram7_leftRows.map Grid.ofRows
private theorem box30316_0_gram7_left_eq : splitChild? row30316Orientation.signs box30316_0_gram7_run0 0 0 9 10 (150168814464292) false = box30316_0_gram7_left := by decide +kernel

private def box30316_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram7_run0 0 0 9 10 (150168814464292) true).map Grid.toRows)
private def box30316_0_gram7_right : Option (Grid 12) := box30316_0_gram7_rightRows.map Grid.ofRows
private theorem box30316_0_gram7_right_eq : splitChild? row30316Orientation.signs box30316_0_gram7_run0 0 0 9 10 (150168814464292) true = box30316_0_gram7_right := by decide +kernel

private def box30316_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram7_left.bind (run row30316Orientation.signs 7 0x21a953a7719575a993a7a29591a2))).map Grid.toRows)
private def box30316_0_gram8_run0 : Option (Grid 12) := box30316_0_gram8_run0Rows.map Grid.ofRows
private theorem box30316_0_gram8_run0_eq : (box30316_0_gram7_left.bind (run row30316Orientation.signs 7 0x21a953a7719575a993a7a29591a2)) = box30316_0_gram8_run0 := by decide +kernel

private theorem box30316_0_gram8_run : box30316_0_gram7_left.bind (run row30316Orientation.signs 7 0x21a953a7719575a993a7a29591a2) = box30316_0_gram8_run0 :=
  box30316_0_gram8_run0_eq

private def box30316_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram8_run0 0 0 8 9 (85065168438236) false).map Grid.toRows)
private def box30316_0_gram8_left : Option (Grid 12) := box30316_0_gram8_leftRows.map Grid.ofRows
private theorem box30316_0_gram8_left_eq : splitChild? row30316Orientation.signs box30316_0_gram8_run0 0 0 8 9 (85065168438236) false = box30316_0_gram8_left := by decide +kernel

private def box30316_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram8_run0 0 0 8 9 (85065168438236) true).map Grid.toRows)
private def box30316_0_gram8_right : Option (Grid 12) := box30316_0_gram8_rightRows.map Grid.ofRows
private theorem box30316_0_gram8_right_eq : splitChild? row30316Orientation.signs box30316_0_gram8_run0 0 0 8 9 (85065168438236) true = box30316_0_gram8_right := by decide +kernel

private def box30316_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram8_left.bind (run row30316Orientation.signs 10 0xb2a131ba64b9b2a5a265b1a4b19465baba98b498))).map Grid.toRows)
private def box30316_0_gram9_run0 : Option (Grid 12) := box30316_0_gram9_run0Rows.map Grid.ofRows
private theorem box30316_0_gram9_run0_eq : (box30316_0_gram8_left.bind (run row30316Orientation.signs 10 0xb2a131ba64b9b2a5a265b1a4b19465baba98b498)) = box30316_0_gram9_run0 := by decide +kernel

private theorem box30316_0_gram9_run : box30316_0_gram8_left.bind (run row30316Orientation.signs 10 0xb2a131ba64b9b2a5a265b1a4b19465baba98b498) = box30316_0_gram9_run0 :=
  box30316_0_gram9_run0_eq

private def box30316_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram9_run0 0 0 9 10 (131123062657795) false).map Grid.toRows)
private def box30316_0_gram9_left : Option (Grid 12) := box30316_0_gram9_leftRows.map Grid.ofRows
private theorem box30316_0_gram9_left_eq : splitChild? row30316Orientation.signs box30316_0_gram9_run0 0 0 9 10 (131123062657795) false = box30316_0_gram9_left := by decide +kernel

private def box30316_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram9_run0 0 0 9 10 (131123062657795) true).map Grid.toRows)
private def box30316_0_gram9_right : Option (Grid 12) := box30316_0_gram9_rightRows.map Grid.ofRows
private theorem box30316_0_gram9_right_eq : splitChild? row30316Orientation.signs box30316_0_gram9_run0 0 0 9 10 (131123062657795) true = box30316_0_gram9_right := by decide +kernel

private def box30316_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram9_left.bind (run row30316Orientation.signs 32 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120321032a921a993a731b592a5a195b265a265b194b293a29365a291a2a392321021a993a753a731b5b194a29391a2a392321075a963a953a921a996a592a5a295))).map Grid.toRows)
private def box30316_0_gram10_run0 : Option (Grid 12) := box30316_0_gram10_run0Rows.map Grid.ofRows
private theorem box30316_0_gram10_run0_eq : (box30316_0_gram9_left.bind (run row30316Orientation.signs 32 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120321032a921a993a731b592a5a195b265a265b194b293a29365a291a2a392321021a993a753a731b5b194a29391a2a392321075a963a953a921a996a592a5a295)) = box30316_0_gram10_run0 := by decide +kernel

private def box30316_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram10_run0.bind (run row30316Orientation.signs 20 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120))).map Grid.toRows)
private def box30316_0_gram10_run32 : Option (Grid 12) := box30316_0_gram10_run32Rows.map Grid.ofRows
private theorem box30316_0_gram10_run32_eq : (box30316_0_gram10_run0.bind (run row30316Orientation.signs 20 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120)) = box30316_0_gram10_run32 := by decide +kernel

private theorem box30316_0_gram10_run : box30316_0_gram9_left.bind (run row30316Orientation.signs 52 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120321032a921a993a731b592a5a195b265a265b194b293a29365a291a2a392321021a993a753a731b5b194a29391a2a392321075a963a953a921a996a592a5a295) = box30316_0_gram10_run32 :=
  run_from_eq row30316Orientation.signs 32 20 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120321032a921a993a731b592a5a195b265a265b194b293a29365a291a2a392321021a993a753a731b5b194a29391a2a392321075a963a953a921a996a592a5a295 box30316_0_gram10_run0_eq (box30316_0_gram10_run32_eq)

def box30316_0_gram10 : Tree 12 := .close 52 0xb32121303120321032a993a731b592a5b265a265b1a421b3b593a29365a2b1a2a392536221303120321032a921a993a731b592a5a195b265a265b194b293a29365a291a2a392321021a993a753a731b5b194a29391a2a392321075a963a953a921a996a592a5a295
private theorem box30316_0_gram10_checked : box30316_0_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box30316_0_gram10_run (by decide +kernel)

private def box30316_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram9_right.bind (run row30316Orientation.signs 32 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120321064ba63ba31ba21ba93a753a7a697a1956175b265a265b1a471a4b293a29391a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a19591a4))).map Grid.toRows)
private def box30316_0_gram11_run0 : Option (Grid 12) := box30316_0_gram11_run0Rows.map Grid.ofRows
private theorem box30316_0_gram11_run0_eq : (box30316_0_gram9_right.bind (run row30316Orientation.signs 32 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120321064ba63ba31ba21ba93a753a7a697a1956175b265a265b1a471a4b293a29391a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a19591a4)) = box30316_0_gram11_run0 := by decide +kernel

private def box30316_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram11_run0.bind (run row30316Orientation.signs 16 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120))).map Grid.toRows)
private def box30316_0_gram11_run32 : Option (Grid 12) := box30316_0_gram11_run32Rows.map Grid.ofRows
private theorem box30316_0_gram11_run32_eq : (box30316_0_gram11_run0.bind (run row30316Orientation.signs 16 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120)) = box30316_0_gram11_run32 := by decide +kernel

private theorem box30316_0_gram11_run : box30316_0_gram9_right.bind (run row30316Orientation.signs 48 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120321064ba63ba31ba21ba93a753a7a697a1956175b265a265b1a471a4b293a29391a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a19591a4) = box30316_0_gram11_run32 :=
  run_from_eq row30316Orientation.signs 32 16 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120321064ba63ba31ba21ba93a753a7a697a1956175b265a265b1a471a4b293a29391a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a19591a4 box30316_0_gram11_run0_eq (box30316_0_gram11_run32_eq)

def box30316_0_gram11 : Tree 12 := .close 48 0xb130312021a631b5b165b1a461a4b59365a2b1a25362b0626032b2a121306120321064ba63ba31ba21ba93a753a7a697a1956175b265a265b1a471a4b293a29391a2a39260322130321096ba65ba63ba31ba21ba75a9ba98a39893a7a19591a4
private theorem box30316_0_gram11_checked : box30316_0_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box30316_0_gram11_run (by decide +kernel)

def box30316_0_gram9 : Tree 12 := .split 10 0xb2a131ba64b9b2a5a265b1a4b19465baba98b498 9 10 (131123062657795) box30316_0_gram10 box30316_0_gram11
private theorem box30316_0_gram9_checked : box30316_0_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box30316_0_gram9_run box30316_0_gram9_left_eq box30316_0_gram9_right_eq box30316_0_gram10_checked box30316_0_gram11_checked

private def box30316_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram8_right.bind (run row30316Orientation.signs 32 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032703260323120321054ba21ba72b6b265b793b593b293a293321063ba31ba21ba53a9b39893a7b2a5a265b1a4b194b293321065ba31a8ba98b498a39853988194))).map Grid.toRows)
private def box30316_0_gram12_run0 : Option (Grid 12) := box30316_0_gram12_run0Rows.map Grid.ofRows
private theorem box30316_0_gram12_run0_eq : (box30316_0_gram8_right.bind (run row30316Orientation.signs 32 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032703260323120321054ba21ba72b6b265b793b593b293a293321063ba31ba21ba53a9b39893a7b2a5a265b1a4b194b293321065ba31a8ba98b498a39853988194)) = box30316_0_gram12_run0 := by decide +kernel

private def box30316_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram12_run0.bind (run row30316Orientation.signs 23 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032))).map Grid.toRows)
private def box30316_0_gram12_run32 : Option (Grid 12) := box30316_0_gram12_run32Rows.map Grid.ofRows
private theorem box30316_0_gram12_run32_eq : (box30316_0_gram12_run0.bind (run row30316Orientation.signs 23 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032)) = box30316_0_gram12_run32 := by decide +kernel

private theorem box30316_0_gram12_run : box30316_0_gram8_right.bind (run row30316Orientation.signs 55 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032703260323120321054ba21ba72b6b265b793b593b293a293321063ba31ba21ba53a9b39893a7b2a5a265b1a4b194b293321065ba31a8ba98b498a39853988194) = box30316_0_gram12_run32 :=
  run_from_eq row30316Orientation.signs 32 23 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032703260323120321054ba21ba72b6b265b793b593b293a293321063ba31ba21ba53a9b39893a7b2a5a265b1a4b194b293321065ba31a8ba98b498a39853988194 box30316_0_gram12_run0_eq (box30316_0_gram12_run32_eq)

def box30316_0_gram12 : Tree 12 := .close 55 0xb310b0a4b062a052603240a1405150413120321031ba21ba40bab265a0b350b3b293a07365a2b1a2b062b152b032703260323120321054ba21ba72b6b265b793b593b293a293321063ba31ba21ba53a9b39893a7b2a5a265b1a4b194b293321065ba31a8ba98b498a39853988194
private theorem box30316_0_gram12_checked : box30316_0_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_0_gram12_run (by decide +kernel)

def box30316_0_gram8 : Tree 12 := .split 7 0x21a953a7719575a993a7a29591a2 8 9 (85065168438236) box30316_0_gram9 box30316_0_gram12
private theorem box30316_0_gram8_checked : box30316_0_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box30316_0_gram8_run box30316_0_gram8_left_eq box30316_0_gram8_right_eq box30316_0_gram9_checked box30316_0_gram12_checked

private def box30316_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram7_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_0_gram13_run0 : Option (Grid 12) := box30316_0_gram13_run0Rows.map Grid.ofRows
private theorem box30316_0_gram13_run0_eq : (box30316_0_gram7_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_0_gram13_run0 := by decide +kernel

private theorem box30316_0_gram13_run : box30316_0_gram7_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_0_gram13_run0 :=
  box30316_0_gram13_run0_eq

def box30316_0_gram13 : Tree 12 := .close 1 0xa098
private theorem box30316_0_gram13_checked : box30316_0_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30316_0_gram13_run (by decide +kernel)

def box30316_0_gram7 : Tree 12 := .split 1 0xa398 9 10 (150168814464292) box30316_0_gram8 box30316_0_gram13
private theorem box30316_0_gram7_checked : box30316_0_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30316_0_gram7_run box30316_0_gram7_left_eq box30316_0_gram7_right_eq box30316_0_gram8_checked box30316_0_gram13_checked

def box30316_0_gram3 : Tree 12 := .split 1 0x96ba 8 9 (61246738316794) box30316_0_gram4 box30316_0_gram7
private theorem box30316_0_gram3_checked : box30316_0_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_0_gram3_run box30316_0_gram3_left_eq box30316_0_gram3_right_eq box30316_0_gram4_checked box30316_0_gram7_checked

def box30316_0_gram1 : Tree 12 := .split 0 0x0 9 10 (112077310851298) box30316_0_gram2 box30316_0_gram3
private theorem box30316_0_gram1_checked : box30316_0_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_0_gram1_run box30316_0_gram1_left_eq box30316_0_gram1_right_eq box30316_0_gram2_checked box30316_0_gram3_checked

private def box30316_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram0_right.bind (run row30316Orientation.signs 16 0x21a931a88194985391a221a953a7a3878792a97275985398a29582959184a983))).map Grid.toRows)
private def box30316_0_gram14_run0 : Option (Grid 12) := box30316_0_gram14_run0Rows.map Grid.ofRows
private theorem box30316_0_gram14_run0_eq : (box30316_0_gram0_right.bind (run row30316Orientation.signs 16 0x21a931a88194985391a221a953a7a3878792a97275985398a29582959184a983)) = box30316_0_gram14_run0 := by decide +kernel

private theorem box30316_0_gram14_run : box30316_0_gram0_right.bind (run row30316Orientation.signs 16 0x21a931a88194985391a221a953a7a3878792a97275985398a29582959184a983) = box30316_0_gram14_run0 :=
  box30316_0_gram14_run0_eq

private def box30316_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram14_run0 0 0 9 10 (86617640817764) false).map Grid.toRows)
private def box30316_0_gram14_left : Option (Grid 12) := box30316_0_gram14_leftRows.map Grid.ofRows
private theorem box30316_0_gram14_left_eq : splitChild? row30316Orientation.signs box30316_0_gram14_run0 0 0 9 10 (86617640817764) false = box30316_0_gram14_left := by decide +kernel

private def box30316_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_0_gram14_run0 0 0 9 10 (86617640817764) true).map Grid.toRows)
private def box30316_0_gram14_right : Option (Grid 12) := box30316_0_gram14_rightRows.map Grid.ofRows
private theorem box30316_0_gram14_right_eq : splitChild? row30316Orientation.signs box30316_0_gram14_run0 0 0 9 10 (86617640817764) true = box30316_0_gram14_right := by decide +kernel

private def box30316_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4))).map Grid.toRows)
private def box30316_0_gram15_run0 : Option (Grid 12) := box30316_0_gram15_run0Rows.map Grid.ofRows
private theorem box30316_0_gram15_run0_eq : (box30316_0_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4)) = box30316_0_gram15_run0 := by decide +kernel

private theorem box30316_0_gram15_run : box30316_0_gram14_left.bind (run row30316Orientation.signs 5 0x21a921a5a295a19591a4) = box30316_0_gram15_run0 :=
  box30316_0_gram15_run0_eq

def box30316_0_gram15 : Tree 12 := .close 5 0x21a921a5a295a19591a4
private theorem box30316_0_gram15_checked : box30316_0_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box30316_0_gram15_run (by decide +kernel)

private def box30316_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram14_right.bind (run row30316Orientation.signs 32 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a48194b593b293a293a98365a291a23120321021a931a893a792a5a2658194a293a98365a291a2321021a9b498a398539893a7a26598a4a29365a291a2a3923210))).map Grid.toRows)
private def box30316_0_gram16_run0 : Option (Grid 12) := box30316_0_gram16_run0Rows.map Grid.ofRows
private theorem box30316_0_gram16_run0_eq : (box30316_0_gram14_right.bind (run row30316Orientation.signs 32 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a48194b593b293a293a98365a291a23120321021a931a893a792a5a2658194a293a98365a291a2321021a9b498a398539893a7a26598a4a29365a291a2a3923210)) = box30316_0_gram16_run0 := by decide +kernel

private def box30316_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_0_gram16_run0.bind (run row30316Orientation.signs 32 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a4))).map Grid.toRows)
private def box30316_0_gram16_run32 : Option (Grid 12) := box30316_0_gram16_run32Rows.map Grid.ofRows
private theorem box30316_0_gram16_run32_eq : (box30316_0_gram16_run0.bind (run row30316Orientation.signs 32 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a4)) = box30316_0_gram16_run32 := by decide +kernel

private theorem box30316_0_gram16_run : box30316_0_gram14_right.bind (run row30316Orientation.signs 64 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a48194b593b293a293a98365a291a23120321021a931a893a792a5a2658194a293a98365a291a2321021a9b498a398539893a7a26598a4a29365a291a2a3923210) = box30316_0_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 32 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a48194b593b293a293a98365a291a23120321021a931a893a792a5a2658194a293a98365a291a2321021a9b498a398539893a7a26598a4a29365a291a2a3923210 box30316_0_gram16_run0_eq (box30316_0_gram16_run32_eq)

def box30316_0_gram16 : Tree 12 := .close 64 0xb1303120b31031a8a1952185b1a4b194819485938293b1a291a2b062b152b032603221303120321063a953a921a931a896a793a796a592a5ba65b265a26591a48194b593b293a293a98365a291a23120321021a931a893a792a5a2658194a293a98365a291a2321021a9b498a398539893a7a26598a4a29365a291a2a3923210
private theorem box30316_0_gram16_checked : box30316_0_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box30316_0_gram16_run (by decide +kernel)

def box30316_0_gram14 : Tree 12 := .split 16 0x21a931a88194985391a221a953a7a3878792a97275985398a29582959184a983 9 10 (86617640817764) box30316_0_gram15 box30316_0_gram16
private theorem box30316_0_gram14_checked : box30316_0_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_0_gram14_run box30316_0_gram14_left_eq box30316_0_gram14_right_eq box30316_0_gram15_checked box30316_0_gram16_checked

def box30316_0_gram0 : Tree 12 := .split 5 0x85a6a26565a261a5a265 8 9 (108883598559678) box30316_0_gram1 box30316_0_gram14
private theorem box30316_0_gram0_checked : box30316_0_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_0_start = true :=
  Tree.checkToFrom_split_eq box30316_0_gram0_run box30316_0_gram0_left_eq box30316_0_gram0_right_eq box30316_0_gram1_checked box30316_0_gram14_checked

def box30316_0 : CoherenceTree 12 := .box box30316_0_gram0

theorem box30316_0_checked : box30316_0.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30316_0_gram0)
    box30316_0_start_eq box30316_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

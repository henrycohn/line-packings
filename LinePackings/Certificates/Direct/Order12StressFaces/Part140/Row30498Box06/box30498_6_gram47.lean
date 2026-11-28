module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram3_right.bind (run row30498Orientation.signs 23 0x65a7a27676a2a120a27676a250a2a27676a2a0822150a27676a250a2a08270a6a27676a2a0828762a27676a2a062))).map Grid.toRows)
private def box30498_6_gram47_run0 : Option (Grid 12) := box30498_6_gram47_run0Rows.map Grid.ofRows
private theorem box30498_6_gram47_run0_eq : (box30498_6_gram3_right.bind (run row30498Orientation.signs 23 0x65a7a27676a2a120a27676a250a2a27676a2a0822150a27676a250a2a08270a6a27676a2a0828762a27676a2a062)) = box30498_6_gram47_run0 := by decide +kernel

private theorem box30498_6_gram47_run : box30498_6_gram3_right.bind (run row30498Orientation.signs 23 0x65a7a27676a2a120a27676a250a2a27676a2a0822150a27676a250a2a08270a6a27676a2a0828762a27676a2a062) = box30498_6_gram47_run0 :=
  box30498_6_gram47_run0_eq

private def box30498_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram47_run0 0 0 5 10 (60198106232490) false).map Grid.toRows)
private def box30498_6_gram47_left : Option (Grid 12) := box30498_6_gram47_leftRows.map Grid.ofRows
private theorem box30498_6_gram47_left_eq : splitChild? row30498Orientation.signs box30498_6_gram47_run0 0 0 5 10 (60198106232490) false = box30498_6_gram47_left := by decide +kernel

private def box30498_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram47_run0 0 0 5 10 (60198106232490) true).map Grid.toRows)
private def box30498_6_gram47_right : Option (Grid 12) := box30498_6_gram47_rightRows.map Grid.ofRows
private theorem box30498_6_gram47_right_eq : splitChild? row30498Orientation.signs box30498_6_gram47_run0 0 0 5 10 (60198106232490) true = box30498_6_gram47_right := by decide +kernel

private def box30498_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram47_left.bind (run row30498Orientation.signs 32 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2a08275625471b7617120421095b7b7a6a27640a5b76576a265a270a2a082ba62b7627562615254a12150a276b265a15476a265a250a2a082a15254a165a02150))).map Grid.toRows)
private def box30498_6_gram48_run0 : Option (Grid 12) := box30498_6_gram48_run0Rows.map Grid.ofRows
private theorem box30498_6_gram48_run0_eq : (box30498_6_gram47_left.bind (run row30498Orientation.signs 32 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2a08275625471b7617120421095b7b7a6a27640a5b76576a265a270a2a082ba62b7627562615254a12150a276b265a15476a265a250a2a082a15254a165a02150)) = box30498_6_gram48_run0 := by decide +kernel

private def box30498_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram48_run0.bind (run row30498Orientation.signs 32 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2))).map Grid.toRows)
private def box30498_6_gram48_run32 : Option (Grid 12) := box30498_6_gram48_run32Rows.map Grid.ofRows
private theorem box30498_6_gram48_run32_eq : (box30498_6_gram48_run0.bind (run row30498Orientation.signs 32 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2)) = box30498_6_gram48_run32 := by decide +kernel

private def box30498_6_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram48_run32.bind (run row30498Orientation.signs 6 0xb391b371b761316071b963a7))).map Grid.toRows)
private def box30498_6_gram48_run64 : Option (Grid 12) := box30498_6_gram48_run64Rows.map Grid.ofRows
private theorem box30498_6_gram48_run64_eq : (box30498_6_gram48_run32.bind (run row30498Orientation.signs 6 0xb391b371b761316071b963a7)) = box30498_6_gram48_run64 := by decide +kernel

private theorem box30498_6_gram48_run : box30498_6_gram47_left.bind (run row30498Orientation.signs 70 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2a08275625471b7617120421095b7b7a6a27640a5b76576a265a270a2a082ba62b7627562615254a12150a276b265a15476a265a250a2a082a15254a165a02150) = box30498_6_gram48_run64 :=
  run_from_eq row30498Orientation.signs 32 38 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2a08275625471b7617120421095b7b7a6a27640a5b76576a265a270a2a082ba62b7627562615254a12150a276b265a15476a265a250a2a082a15254a165a02150 box30498_6_gram48_run0_eq (run_from_eq row30498Orientation.signs 32 6 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2 box30498_6_gram48_run32_eq (box30498_6_gram48_run64_eq))

def box30498_6_gram48 : Tree 12 := .close 70 0xb391b371b761316071b963a7b1759175b76591a461a4a194719465a264a2a382607275626452a152615242512150712095b732a75497a387a27674a542a5a975917587a276a265a270a250a2a08275625471b7617120421095b7b7a6a27640a5b76576a265a270a2a082ba62b7627562615254a12150a276b265a15476a265a250a2a082a15254a165a02150
private theorem box30498_6_gram48_checked : box30498_6_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram48_run (by decide +kernel)

private def box30498_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram47_right.bind (run row30498Orientation.signs 12 0x7120b7a6ba62a1522150b265807387a265a270a250a2a082))).map Grid.toRows)
private def box30498_6_gram49_run0 : Option (Grid 12) := box30498_6_gram49_run0Rows.map Grid.ofRows
private theorem box30498_6_gram49_run0_eq : (box30498_6_gram47_right.bind (run row30498Orientation.signs 12 0x7120b7a6ba62a1522150b265807387a265a270a250a2a082)) = box30498_6_gram49_run0 := by decide +kernel

private theorem box30498_6_gram49_run : box30498_6_gram47_right.bind (run row30498Orientation.signs 12 0x7120b7a6ba62a1522150b265807387a265a270a250a2a082) = box30498_6_gram49_run0 :=
  box30498_6_gram49_run0_eq

private def box30498_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram49_run0 0 0 5 10 (80265105305746) false).map Grid.toRows)
private def box30498_6_gram49_left : Option (Grid 12) := box30498_6_gram49_leftRows.map Grid.ofRows
private theorem box30498_6_gram49_left_eq : splitChild? row30498Orientation.signs box30498_6_gram49_run0 0 0 5 10 (80265105305746) false = box30498_6_gram49_left := by decide +kernel

private def box30498_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_6_gram49_run0 0 0 5 10 (80265105305746) true).map Grid.toRows)
private def box30498_6_gram49_right : Option (Grid 12) := box30498_6_gram49_rightRows.map Grid.ofRows
private theorem box30498_6_gram49_right_eq : splitChild? row30498Orientation.signs box30498_6_gram49_run0 0 0 5 10 (80265105305746) true = box30498_6_gram49_right := by decide +kernel

private def box30498_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram49_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1))).map Grid.toRows)
private def box30498_6_gram50_run0 : Option (Grid 12) := box30498_6_gram50_run0Rows.map Grid.ofRows
private theorem box30498_6_gram50_run0_eq : (box30498_6_gram49_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1)) = box30498_6_gram50_run0 := by decide +kernel

private theorem box30498_6_gram50_run : box30498_6_gram49_left.bind (run row30498Orientation.signs 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1) = box30498_6_gram50_run0 :=
  box30498_6_gram50_run0_eq

def box30498_6_gram50 : Tree 12 := .close 18 0x21b521a5b1a4a154ba62a152b4715471215054b7b497b175b765b26575a265a250a254a1
private theorem box30498_6_gram50_checked : box30498_6_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram50_run (by decide +kernel)

private def box30498_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram49_right.bind (run row30498Orientation.signs 26 0x50a4a0825471405150417120541040bab4975497807387a2b0a270a250a2a082ba627562b052b47195b782a5b765b26575a265a2))).map Grid.toRows)
private def box30498_6_gram51_run0 : Option (Grid 12) := box30498_6_gram51_run0Rows.map Grid.ofRows
private theorem box30498_6_gram51_run0_eq : (box30498_6_gram49_right.bind (run row30498Orientation.signs 26 0x50a4a0825471405150417120541040bab4975497807387a2b0a270a250a2a082ba627562b052b47195b782a5b765b26575a265a2)) = box30498_6_gram51_run0 := by decide +kernel

private theorem box30498_6_gram51_run : box30498_6_gram49_right.bind (run row30498Orientation.signs 26 0x50a4a0825471405150417120541040bab4975497807387a2b0a270a250a2a082ba627562b052b47195b782a5b765b26575a265a2) = box30498_6_gram51_run0 :=
  box30498_6_gram51_run0_eq

def box30498_6_gram51 : Tree 12 := .close 26 0x50a4a0825471405150417120541040bab4975497807387a2b0a270a250a2a082ba627562b052b47195b782a5b765b26575a265a2
private theorem box30498_6_gram51_checked : box30498_6_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box30498_6_gram51_run (by decide +kernel)

def box30498_6_gram49 : Tree 12 := .split 12 0x7120b7a6ba62a1522150b265807387a265a270a250a2a082 5 10 (80265105305746) box30498_6_gram50 box30498_6_gram51
private theorem box30498_6_gram49_checked : box30498_6_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram47_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram49_run box30498_6_gram49_left_eq box30498_6_gram49_right_eq box30498_6_gram50_checked box30498_6_gram51_checked

def box30498_6_gram47 : Tree 12 := .split 23 0x65a7a27676a2a120a27676a250a2a27676a2a0822150a27676a250a2a08270a6a27676a2a0828762a27676a2a062 5 10 (60198106232490) box30498_6_gram48 box30498_6_gram49
theorem box30498_6_gram47_checked : box30498_6_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30498_6_gram47_run box30498_6_gram47_left_eq box30498_6_gram47_right_eq box30498_6_gram48_checked box30498_6_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

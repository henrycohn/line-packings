module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154))).map Grid.toRows)
private def box30129_7_gram5_run0 : Option (Grid 12) := box30129_7_gram5_run0Rows.map Grid.ofRows
private theorem box30129_7_gram5_run0_eq : (box30129_7_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154)) = box30129_7_gram5_run0 := by decide +kernel

private theorem box30129_7_gram5_run : box30129_7_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154) = box30129_7_gram5_run0 :=
  box30129_7_gram5_run0_eq

private def box30129_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram5_run0 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram5_left : Option (Grid 12) := box30129_7_gram5_leftRows.map Grid.ofRows
private theorem box30129_7_gram5_left_eq : splitChild? row30129Orientation.signs box30129_7_gram5_run0 0 0 2 8 (-169868133004791) false = box30129_7_gram5_left := by decide +kernel

private def box30129_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram5_run0 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram5_right : Option (Grid 12) := box30129_7_gram5_rightRows.map Grid.ofRows
private theorem box30129_7_gram5_right_eq : splitChild? row30129Orientation.signs box30129_7_gram5_run0 0 0 2 8 (-169868133004791) true = box30129_7_gram5_right := by decide +kernel

private def box30129_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram5_left.bind (run row30129Orientation.signs 6 0x549131707195b194b4957594))).map Grid.toRows)
private def box30129_7_gram6_run0 : Option (Grid 12) := box30129_7_gram6_run0Rows.map Grid.ofRows
private theorem box30129_7_gram6_run0_eq : (box30129_7_gram5_left.bind (run row30129Orientation.signs 6 0x549131707195b194b4957594)) = box30129_7_gram6_run0 := by decide +kernel

private theorem box30129_7_gram6_run : box30129_7_gram5_left.bind (run row30129Orientation.signs 6 0x549131707195b194b4957594) = box30129_7_gram6_run0 :=
  box30129_7_gram6_run0_eq

private def box30129_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram6_run0 0 0 5 8 (-111080699513691) false).map Grid.toRows)
private def box30129_7_gram6_left : Option (Grid 12) := box30129_7_gram6_leftRows.map Grid.ofRows
private theorem box30129_7_gram6_left_eq : splitChild? row30129Orientation.signs box30129_7_gram6_run0 0 0 5 8 (-111080699513691) false = box30129_7_gram6_left := by decide +kernel

private def box30129_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram6_run0 0 0 5 8 (-111080699513691) true).map Grid.toRows)
private def box30129_7_gram6_right : Option (Grid 12) := box30129_7_gram6_rightRows.map Grid.ofRows
private theorem box30129_7_gram6_right_eq : splitChild? row30129Orientation.signs box30129_7_gram6_run0 0 0 5 8 (-111080699513691) true = box30129_7_gram6_right := by decide +kernel

private def box30129_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8b1a6a6b586b5ba856582865261528052614285ba21baa6b864b8a2b842b8b2a886b564b5a1b581b5ba85a285b265b1946582865285ba64b886b5b495ba85b5a8))).map Grid.toRows)
private def box30129_7_gram7_run0 : Option (Grid 12) := box30129_7_gram7_run0Rows.map Grid.ofRows
private theorem box30129_7_gram7_run0_eq : (box30129_7_gram6_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8b1a6a6b586b5ba856582865261528052614285ba21baa6b864b8a2b842b8b2a886b564b5a1b581b5ba85a285b265b1946582865285ba64b886b5b495ba85b5a8)) = box30129_7_gram7_run0 := by decide +kernel

private def box30129_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8))).map Grid.toRows)
private def box30129_7_gram7_run32 : Option (Grid 12) := box30129_7_gram7_run32Rows.map Grid.ofRows
private theorem box30129_7_gram7_run32_eq : (box30129_7_gram7_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8)) = box30129_7_gram7_run32 := by decide +kernel

private def box30129_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram7_run32.bind (run row30129Orientation.signs 25 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b052))).map Grid.toRows)
private def box30129_7_gram7_run64 : Option (Grid 12) := box30129_7_gram7_run64Rows.map Grid.ofRows
private theorem box30129_7_gram7_run64_eq : (box30129_7_gram7_run32.bind (run row30129Orientation.signs 25 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b052)) = box30129_7_gram7_run64 := by decide +kernel

private theorem box30129_7_gram7_run : box30129_7_gram6_left.bind (run row30129Orientation.signs 89 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8b1a6a6b586b5ba856582865261528052614285ba21baa6b864b8a2b842b8b2a886b564b5a1b581b5ba85a285b265b1946582865285ba64b886b5b495ba85b5a8) = box30129_7_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 57 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8b1a6a6b586b5ba856582865261528052614285ba21baa6b864b8a2b842b8b2a886b564b5a1b581b5ba85a285b265b1946582865285ba64b886b5b495ba85b5a8 box30129_7_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 25 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8 box30129_7_gram7_run32_eq (box30129_7_gram7_run64_eq))

def box30129_7_gram7 : Tree 12 := .close 89 0x6073764270a160a1a071a061645171206120721061baa1b5a0b5605470634062a05250b140816451765460546582b062b0528052603250415021321021b572a521baa6b8a2b842b8b2a8b1a6a6b586b564b5a1b5ba85a285b265658286526152b1a6a6b586b565826152408185ba61baa6b8b1a6a6b586b5ba856582865261528052614285ba21baa6b864b8a2b842b8b2a886b564b5a1b581b5ba85a285b265b1946582865285ba64b886b5b495ba85b5a8
private theorem box30129_7_gram7_checked : box30129_7_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram7_run (by decide +kernel)

private def box30129_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram6_right.bind (run row30129Orientation.signs 7 0x86b5658286526582865265828652))).map Grid.toRows)
private def box30129_7_gram8_run0 : Option (Grid 12) := box30129_7_gram8_run0Rows.map Grid.ofRows
private theorem box30129_7_gram8_run0_eq : (box30129_7_gram6_right.bind (run row30129Orientation.signs 7 0x86b5658286526582865265828652)) = box30129_7_gram8_run0 := by decide +kernel

private theorem box30129_7_gram8_run : box30129_7_gram6_right.bind (run row30129Orientation.signs 7 0x86b5658286526582865265828652) = box30129_7_gram8_run0 :=
  box30129_7_gram8_run0_eq

private def box30129_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram8_run0 0 0 2 8 (-188305751699384) false).map Grid.toRows)
private def box30129_7_gram8_left : Option (Grid 12) := box30129_7_gram8_leftRows.map Grid.ofRows
private theorem box30129_7_gram8_left_eq : splitChild? row30129Orientation.signs box30129_7_gram8_run0 0 0 2 8 (-188305751699384) false = box30129_7_gram8_left := by decide +kernel

private def box30129_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram8_run0 0 0 2 8 (-188305751699384) true).map Grid.toRows)
private def box30129_7_gram8_right : Option (Grid 12) := box30129_7_gram8_rightRows.map Grid.ofRows
private theorem box30129_7_gram8_right_eq : splitChild? row30129Orientation.signs box30129_7_gram8_run0 0 0 2 8 (-188305751699384) true = box30129_7_gram8_right := by decide +kernel

private def box30129_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram8_left.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652))).map Grid.toRows)
private def box30129_7_gram9_run0 : Option (Grid 12) := box30129_7_gram9_run0Rows.map Grid.ofRows
private theorem box30129_7_gram9_run0_eq : (box30129_7_gram8_left.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652)) = box30129_7_gram9_run0 := by decide +kernel

private theorem box30129_7_gram9_run : box30129_7_gram8_left.bind (run row30129Orientation.signs 7 0x865265b88562865286b565828652) = box30129_7_gram9_run0 :=
  box30129_7_gram9_run0_eq

def box30129_7_gram9 : Tree 12 := .close 7 0x865265b88562865286b565828652
private theorem box30129_7_gram9_checked : box30129_7_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram9_run (by decide +kernel)

private def box30129_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram8_right.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85a685a46581a421947654a68265828562865261526142a6b864b8a2b842a8b28686b56485a4652194a68265828652a6b864b842b8b2a886b5a285b26565828052))).map Grid.toRows)
private def box30129_7_gram10_run0 : Option (Grid 12) := box30129_7_gram10_run0Rows.map Grid.ofRows
private theorem box30129_7_gram10_run0_eq : (box30129_7_gram8_right.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85a685a46581a421947654a68265828562865261526142a6b864b8a2b842a8b28686b56485a4652194a68265828652a6b864b842b8b2a886b5a285b26565828052)) = box30129_7_gram10_run0 := by decide +kernel

private def box30129_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram10_run0.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85))).map Grid.toRows)
private def box30129_7_gram10_run32 : Option (Grid 12) := box30129_7_gram10_run32Rows.map Grid.ofRows
private theorem box30129_7_gram10_run32_eq : (box30129_7_gram10_run0.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85)) = box30129_7_gram10_run32 := by decide +kernel

private def box30129_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram10_run32.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a8))).map Grid.toRows)
private def box30129_7_gram10_run64 : Option (Grid 12) := box30129_7_gram10_run64Rows.map Grid.ofRows
private theorem box30129_7_gram10_run64_eq : (box30129_7_gram10_run32.bind (run row30129Orientation.signs 32 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a8)) = box30129_7_gram10_run64 := by decide +kernel

private def box30129_7_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram10_run64.bind (run row30129Orientation.signs 1 0x6130))).map Grid.toRows)
private def box30129_7_gram10_run96 : Option (Grid 12) := box30129_7_gram10_run96Rows.map Grid.ofRows
private theorem box30129_7_gram10_run96_eq : (box30129_7_gram10_run64.bind (run row30129Orientation.signs 1 0x6130)) = box30129_7_gram10_run96 := by decide +kernel

private theorem box30129_7_gram10_run : box30129_7_gram8_right.bind (run row30129Orientation.signs 97 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85a685a46581a421947654a68265828562865261526142a6b864b8a2b842a8b28686b56485a4652194a68265828652a6b864b842b8b2a886b5a285b26565828052) = box30129_7_gram10_run96 :=
  run_from_eq row30129Orientation.signs 32 65 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85a685a46581a421947654a68265828562865261526142a6b864b8a2b842a8b28686b56485a4652194a68265828652a6b864b842b8b2a886b5a285b26565828052 box30129_7_gram10_run0_eq (run_from_eq row30129Orientation.signs 32 33 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85 box30129_7_gram10_run32_eq (run_from_eq row30129Orientation.signs 32 1 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a8 box30129_7_gram10_run64_eq (box30129_7_gram10_run96_eq)))

def box30129_7_gram10 : Tree 12 := .close 97 0x613061b831a786b5719571a47594b1948194a1846074986476546054607370636582856286526032b4914081a36196516451504150213170321064b861b8b4a874a898b6b1a686b5ba85a685a46571a4b1948194a184986498549654765421547063658285628652615240819651645161baa6b864b8b4a874a842a8b1a686b5ba85a685a46581a421947654a68265828562865261526142a6b864b8a2b842a8b28686b56485a4652194a68265828652a6b864b842b8b2a886b5a285b26565828052
private theorem box30129_7_gram10_checked : box30129_7_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram10_run (by decide +kernel)

def box30129_7_gram8 : Tree 12 := .split 7 0x86b5658286526582865265828652 2 8 (-188305751699384) box30129_7_gram9 box30129_7_gram10
private theorem box30129_7_gram8_checked : box30129_7_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram8_run box30129_7_gram8_left_eq box30129_7_gram8_right_eq box30129_7_gram9_checked box30129_7_gram10_checked

def box30129_7_gram6 : Tree 12 := .split 6 0x549131707195b194b4957594 5 8 (-111080699513691) box30129_7_gram7 box30129_7_gram8
private theorem box30129_7_gram6_checked : box30129_7_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram6_run box30129_7_gram6_left_eq box30129_7_gram6_right_eq box30129_7_gram7_checked box30129_7_gram8_checked

private def box30129_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram5_right.bind (run row30129Orientation.signs 22 0x42b82194b25442b8b254549142b87195b194b2549154549142b872a5b495a285b26575949854915465825491))).map Grid.toRows)
private def box30129_7_gram11_run0 : Option (Grid 12) := box30129_7_gram11_run0Rows.map Grid.ofRows
private theorem box30129_7_gram11_run0_eq : (box30129_7_gram5_right.bind (run row30129Orientation.signs 22 0x42b82194b25442b8b254549142b87195b194b2549154549142b872a5b495a285b26575949854915465825491)) = box30129_7_gram11_run0 := by decide +kernel

private theorem box30129_7_gram11_run : box30129_7_gram5_right.bind (run row30129Orientation.signs 22 0x42b82194b25442b8b254549142b87195b194b2549154549142b872a5b495a285b26575949854915465825491) = box30129_7_gram11_run0 :=
  box30129_7_gram11_run0_eq

private def box30129_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram11_run0 0 0 5 8 (-111080699513691) false).map Grid.toRows)
private def box30129_7_gram11_left : Option (Grid 12) := box30129_7_gram11_leftRows.map Grid.ofRows
private theorem box30129_7_gram11_left_eq : splitChild? row30129Orientation.signs box30129_7_gram11_run0 0 0 5 8 (-111080699513691) false = box30129_7_gram11_left := by decide +kernel

private def box30129_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram11_run0 0 0 5 8 (-111080699513691) true).map Grid.toRows)
private def box30129_7_gram11_right : Option (Grid 12) := box30129_7_gram11_rightRows.map Grid.ofRows
private theorem box30129_7_gram11_right_eq : splitChild? row30129Orientation.signs box30129_7_gram11_run0 0 0 5 8 (-111080699513691) true = box30129_7_gram11_right := by decide +kernel

private def box30129_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram11_left.bind (run row30129Orientation.signs 32 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154658261523120321085ba61ba42b886b5ba85b265b194b25421546542614285ba64b842b8a6b564b5b495ba85b265b254215464b842b8b5a8b2a886b5a285b185))).map Grid.toRows)
private def box30129_7_gram12_run0 : Option (Grid 12) := box30129_7_gram12_run0Rows.map Grid.ofRows
private theorem box30129_7_gram12_run0_eq : (box30129_7_gram11_left.bind (run row30129Orientation.signs 32 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154658261523120321085ba61ba42b886b5ba85b265b194b25421546542614285ba64b842b8a6b564b5b495ba85b265b254215464b842b8b5a8b2a886b5a285b185)) = box30129_7_gram12_run0 := by decide +kernel

private def box30129_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram12_run0.bind (run row30129Orientation.signs 32 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154))).map Grid.toRows)
private def box30129_7_gram12_run32 : Option (Grid 12) := box30129_7_gram12_run32Rows.map Grid.ofRows
private theorem box30129_7_gram12_run32_eq : (box30129_7_gram12_run0.bind (run row30129Orientation.signs 32 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154)) = box30129_7_gram12_run32 := by decide +kernel

private def box30129_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram12_run32.bind (run row30129Orientation.signs 11 0x407140616451604171206120721064b561b560546073))).map Grid.toRows)
private def box30129_7_gram12_run64 : Option (Grid 12) := box30129_7_gram12_run64Rows.map Grid.ofRows
private theorem box30129_7_gram12_run64_eq : (box30129_7_gram12_run32.bind (run row30129Orientation.signs 11 0x407140616451604171206120721064b561b560546073)) = box30129_7_gram12_run64 := by decide +kernel

private theorem box30129_7_gram12_run : box30129_7_gram11_left.bind (run row30129Orientation.signs 75 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154658261523120321085ba61ba42b886b5ba85b265b194b25421546542614285ba64b842b8a6b564b5b495ba85b265b254215464b842b8b5a8b2a886b5a285b185) = box30129_7_gram12_run64 :=
  run_from_eq row30129Orientation.signs 32 43 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154658261523120321085ba61ba42b886b5ba85b265b194b25421546542614285ba64b842b8a6b564b5b495ba85b265b254215464b842b8b5a8b2a886b5a285b185 box30129_7_gram12_run0_eq (run_from_eq row30129Orientation.signs 32 11 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154 box30129_7_gram12_run32_eq (box30129_7_gram12_run64_eq))

def box30129_7_gram12 : Tree 12 := .close 75 0x407140616451604171206120721064b561b5605460737063406260527642654250b140716451502142b864b57264b254725421547063b0626152b05276426542603264515021321042b864b561b5b265b25472542154658261523120321085ba61ba42b886b5ba85b265b194b25421546542614285ba64b842b8a6b564b5b495ba85b265b254215464b842b8b5a8b2a886b5a285b185
private theorem box30129_7_gram12_checked : box30129_7_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram12_run (by decide +kernel)

private def box30129_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram11_right.bind (run row30129Orientation.signs 18 0x86b564b5658286b5658286b540515021b25492542154658264b886b5ba85428565828652))).map Grid.toRows)
private def box30129_7_gram13_run0 : Option (Grid 12) := box30129_7_gram13_run0Rows.map Grid.ofRows
private theorem box30129_7_gram13_run0_eq : (box30129_7_gram11_right.bind (run row30129Orientation.signs 18 0x86b564b5658286b5658286b540515021b25492542154658264b886b5ba85428565828652)) = box30129_7_gram13_run0 := by decide +kernel

private theorem box30129_7_gram13_run : box30129_7_gram11_right.bind (run row30129Orientation.signs 18 0x86b564b5658286b5658286b540515021b25492542154658264b886b5ba85428565828652) = box30129_7_gram13_run0 :=
  box30129_7_gram13_run0_eq

private def box30129_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram13_run0 0 0 2 8 (-151430514310198) false).map Grid.toRows)
private def box30129_7_gram13_left : Option (Grid 12) := box30129_7_gram13_leftRows.map Grid.ofRows
private theorem box30129_7_gram13_left_eq : splitChild? row30129Orientation.signs box30129_7_gram13_run0 0 0 2 8 (-151430514310198) false = box30129_7_gram13_left := by decide +kernel

private def box30129_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram13_run0 0 0 2 8 (-151430514310198) true).map Grid.toRows)
private def box30129_7_gram13_right : Option (Grid 12) := box30129_7_gram13_rightRows.map Grid.ofRows
private theorem box30129_7_gram13_right_eq : splitChild? row30129Orientation.signs box30129_7_gram13_run0 0 0 2 8 (-151430514310198) true = box30129_7_gram13_right := by decide +kernel

private def box30129_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram13_left.bind (run row30129Orientation.signs 32 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465b26576546054607365824062645164b842a886b561b5a485a4657654605465826152408161baa6b864b8b2a886b5a6856485a285a68265828652815280526142))).map Grid.toRows)
private def box30129_7_gram14_run0 : Option (Grid 12) := box30129_7_gram14_run0Rows.map Grid.ofRows
private theorem box30129_7_gram14_run0_eq : (box30129_7_gram13_left.bind (run row30129Orientation.signs 32 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465b26576546054607365824062645164b842a886b561b5a485a4657654605465826152408161baa6b864b8b2a886b5a6856485a285a68265828652815280526142)) = box30129_7_gram14_run0 := by decide +kernel

private def box30129_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram14_run0.bind (run row30129Orientation.signs 16 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465))).map Grid.toRows)
private def box30129_7_gram14_run32 : Option (Grid 12) := box30129_7_gram14_run32Rows.map Grid.ofRows
private theorem box30129_7_gram14_run32_eq : (box30129_7_gram14_run0.bind (run row30129Orientation.signs 16 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465)) = box30129_7_gram14_run32 := by decide +kernel

private theorem box30129_7_gram14_run : box30129_7_gram13_left.bind (run row30129Orientation.signs 48 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465b26576546054607365824062645164b842a886b561b5a485a4657654605465826152408161baa6b864b8b2a886b5a6856485a285a68265828652815280526142) = box30129_7_gram14_run32 :=
  run_from_eq row30129Orientation.signs 32 16 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465b26576546054607365824062645164b842a886b561b5a485a4657654605465826152408161baa6b864b8b2a886b5a6856485a285a68265828652815280526142 box30129_7_gram14_run0_eq (box30129_7_gram14_run32_eq)

def box30129_7_gram14 : Tree 12 := .close 48 0x604260a1a07140717120721064b842b8b294725421546073706342b886b5b465b26576546054607365824062645164b842a886b561b5a485a4657654605465826152408161baa6b864b8b2a886b5a6856485a285a68265828652815280526142
private theorem box30129_7_gram14_checked : box30129_7_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram14_run (by decide +kernel)

private def box30129_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram13_right.bind (run row30129Orientation.signs 29 0x2071702121707120721021947254706360527642502142b864b56495b265b294219492547254968265829842854242b8b49886b5b26565829842))).map Grid.toRows)
private def box30129_7_gram15_run0 : Option (Grid 12) := box30129_7_gram15_run0Rows.map Grid.ofRows
private theorem box30129_7_gram15_run0_eq : (box30129_7_gram13_right.bind (run row30129Orientation.signs 29 0x2071702121707120721021947254706360527642502142b864b56495b265b294219492547254968265829842854242b8b49886b5b26565829842)) = box30129_7_gram15_run0 := by decide +kernel

private theorem box30129_7_gram15_run : box30129_7_gram13_right.bind (run row30129Orientation.signs 29 0x2071702121707120721021947254706360527642502142b864b56495b265b294219492547254968265829842854242b8b49886b5b26565829842) = box30129_7_gram15_run0 :=
  box30129_7_gram15_run0_eq

def box30129_7_gram15 : Tree 12 := .close 29 0x2071702121707120721021947254706360527642502142b864b56495b265b294219492547254968265829842854242b8b49886b5b26565829842
private theorem box30129_7_gram15_checked : box30129_7_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram15_run (by decide +kernel)

def box30129_7_gram13 : Tree 12 := .split 18 0x86b564b5658286b5658286b540515021b25492542154658264b886b5ba85428565828652 2 8 (-151430514310198) box30129_7_gram14 box30129_7_gram15
private theorem box30129_7_gram13_checked : box30129_7_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram13_run box30129_7_gram13_left_eq box30129_7_gram13_right_eq box30129_7_gram14_checked box30129_7_gram15_checked

def box30129_7_gram11 : Tree 12 := .split 22 0x42b82194b25442b8b254549142b87195b194b2549154549142b872a5b495a285b26575949854915465825491 5 8 (-111080699513691) box30129_7_gram12 box30129_7_gram13
private theorem box30129_7_gram11_checked : box30129_7_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram11_run box30129_7_gram11_left_eq box30129_7_gram11_right_eq box30129_7_gram12_checked box30129_7_gram13_checked

def box30129_7_gram5 : Tree 12 := .split 6 0x915454919154549142959154 2 8 (-169868133004791) box30129_7_gram6 box30129_7_gram11
theorem box30129_7_gram5_checked : box30129_7_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram5_run box30129_7_gram5_left_eq box30129_7_gram5_right_eq box30129_7_gram6_checked box30129_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

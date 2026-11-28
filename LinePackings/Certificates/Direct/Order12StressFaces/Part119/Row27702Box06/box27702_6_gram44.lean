module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram43_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53))).map Grid.toRows)
private def box27702_6_gram44_run0 : Option (Grid 12) := box27702_6_gram44_run0Rows.map Grid.ofRows
private theorem box27702_6_gram44_run0_eq : (box27702_6_gram43_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53)) = box27702_6_gram44_run0 := by decide +kernel

private theorem box27702_6_gram44_run : box27702_6_gram43_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53) = box27702_6_gram44_run0 :=
  box27702_6_gram44_run0_eq

private def box27702_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram44_run0 0 0 1 11 (84361777975328) false).map Grid.toRows)
private def box27702_6_gram44_left : Option (Grid 12) := box27702_6_gram44_leftRows.map Grid.ofRows
private theorem box27702_6_gram44_left_eq : splitChild? row27702Orientation.signs box27702_6_gram44_run0 0 0 1 11 (84361777975328) false = box27702_6_gram44_left := by decide +kernel

private def box27702_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram44_run0 0 0 1 11 (84361777975328) true).map Grid.toRows)
private def box27702_6_gram44_right : Option (Grid 12) := box27702_6_gram44_rightRows.map Grid.ofRows
private theorem box27702_6_gram44_right_eq : splitChild? row27702Orientation.signs box27702_6_gram44_run0 0 0 1 11 (84361777975328) true = box27702_6_gram44_right := by decide +kernel

private theorem box27702_6_gram45_run : box27702_6_gram44_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram44_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram44_left

private def box27702_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram44_left 0 0 3 11 (-105676029396978) false).map Grid.toRows)
private def box27702_6_gram45_left : Option (Grid 12) := box27702_6_gram45_leftRows.map Grid.ofRows
private theorem box27702_6_gram45_left_eq : splitChild? row27702Orientation.signs box27702_6_gram44_left 0 0 3 11 (-105676029396978) false = box27702_6_gram45_left := by decide +kernel

private def box27702_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram44_left 0 0 3 11 (-105676029396978) true).map Grid.toRows)
private def box27702_6_gram45_right : Option (Grid 12) := box27702_6_gram45_rightRows.map Grid.ofRows
private theorem box27702_6_gram45_right_eq : splitChild? row27702Orientation.signs box27702_6_gram44_left 0 0 3 11 (-105676029396978) true = box27702_6_gram45_right := by decide +kernel

private def box27702_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram45_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_6_gram46_run0 : Option (Grid 12) := box27702_6_gram46_run0Rows.map Grid.ofRows
private theorem box27702_6_gram46_run0_eq : (box27702_6_gram45_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031)) = box27702_6_gram46_run0 := by decide +kernel

private theorem box27702_6_gram46_run : box27702_6_gram45_left.bind (run row27702Orientation.signs 8 0x61b3549063b9a3b898b3ba5350b1b031) = box27702_6_gram46_run0 :=
  box27702_6_gram46_run0_eq

private def box27702_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram46_run0 0 0 1 11 (73645499660436) false).map Grid.toRows)
private def box27702_6_gram46_left : Option (Grid 12) := box27702_6_gram46_leftRows.map Grid.ofRows
private theorem box27702_6_gram46_left_eq : splitChild? row27702Orientation.signs box27702_6_gram46_run0 0 0 1 11 (73645499660436) false = box27702_6_gram46_left := by decide +kernel

private def box27702_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram46_run0 0 0 1 11 (73645499660436) true).map Grid.toRows)
private def box27702_6_gram46_right : Option (Grid 12) := box27702_6_gram46_rightRows.map Grid.ofRows
private theorem box27702_6_gram46_right_eq : splitChild? row27702Orientation.signs box27702_6_gram46_run0 0 0 1 11 (73645499660436) true = box27702_6_gram46_right := by decide +kernel

private def box27702_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram46_left.bind (run row27702Orientation.signs 32 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b0321042a7b263a253a2b152b121b0321032b992b6b2635263b26152b021b03210b26121b0b261a4b8a1b561b565b3ba5353b1534121b0849384b154b143b150b1b031))).map Grid.toRows)
private def box27702_6_gram47_run0 : Option (Grid 12) := box27702_6_gram47_run0Rows.map Grid.ofRows
private theorem box27702_6_gram47_run0_eq : (box27702_6_gram46_left.bind (run row27702Orientation.signs 32 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b0321042a7b263a253a2b152b121b0321032b992b6b2635263b26152b021b03210b26121b0b261a4b8a1b561b565b3ba5353b1534121b0849384b154b143b150b1b031)) = box27702_6_gram47_run0 := by decide +kernel

private def box27702_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram47_run0.bind (run row27702Orientation.signs 16 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b03210))).map Grid.toRows)
private def box27702_6_gram47_run32 : Option (Grid 12) := box27702_6_gram47_run32Rows.map Grid.ofRows
private theorem box27702_6_gram47_run32_eq : (box27702_6_gram47_run0.bind (run row27702Orientation.signs 16 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b03210)) = box27702_6_gram47_run32 := by decide +kernel

private theorem box27702_6_gram47_run : box27702_6_gram46_left.bind (run row27702Orientation.signs 48 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b0321042a7b263a253a2b152b121b0321032b992b6b2635263b26152b021b03210b26121b0b261a4b8a1b561b565b3ba5353b1534121b0849384b154b143b150b1b031) = box27702_6_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 16 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b0321042a7b263a253a2b152b121b0321032b992b6b2635263b26152b021b03210b26121b0b261a4b8a1b561b565b3ba5353b1534121b0849384b154b143b150b1b031 box27702_6_gram47_run0_eq (box27702_6_gram47_run32_eq)

def box27702_6_gram47 : Tree 12 := .close 48 0xb04242b1b0414031432121b0b240321042a721b4b263a25352b142b021b0321042a7b263a253a2b152b121b0321032b992b6b2635263b26152b021b03210b26121b0b261a4b8a1b561b565b3ba5353b1534121b0849384b154b143b150b1b031
private theorem box27702_6_gram47_checked : box27702_6_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram47_run (by decide +kernel)

private def box27702_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram46_right.bind (run row27702Orientation.signs 9 0x5341403180b4849384b154b143b1b041b031))).map Grid.toRows)
private def box27702_6_gram48_run0 : Option (Grid 12) := box27702_6_gram48_run0Rows.map Grid.ofRows
private theorem box27702_6_gram48_run0_eq : (box27702_6_gram46_right.bind (run row27702Orientation.signs 9 0x5341403180b4849384b154b143b1b041b031)) = box27702_6_gram48_run0 := by decide +kernel

private theorem box27702_6_gram48_run : box27702_6_gram46_right.bind (run row27702Orientation.signs 9 0x5341403180b4849384b154b143b1b041b031) = box27702_6_gram48_run0 :=
  box27702_6_gram48_run0_eq

private def box27702_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram48_run0 0 0 3 11 (-115745819905985) false).map Grid.toRows)
private def box27702_6_gram48_left : Option (Grid 12) := box27702_6_gram48_leftRows.map Grid.ofRows
private theorem box27702_6_gram48_left_eq : splitChild? row27702Orientation.signs box27702_6_gram48_run0 0 0 3 11 (-115745819905985) false = box27702_6_gram48_left := by decide +kernel

private def box27702_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram48_run0 0 0 3 11 (-115745819905985) true).map Grid.toRows)
private def box27702_6_gram48_right : Option (Grid 12) := box27702_6_gram48_rightRows.map Grid.ofRows
private theorem box27702_6_gram48_right_eq : splitChild? row27702Orientation.signs box27702_6_gram48_run0 0 0 3 11 (-115745819905985) true = box27702_6_gram48_right := by decide +kernel

private def box27702_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram48_left.bind (run row27702Orientation.signs 32 0x42a7a2b142b021b0b490b263b062b26121603250a4b852b6a1b5618465b361b38493819390836083ba53645152b063b9a3b898b386b365b364b391b361b380b3ba5380b150b1b031))).map Grid.toRows)
private def box27702_6_gram49_run0 : Option (Grid 12) := box27702_6_gram49_run0Rows.map Grid.ofRows
private theorem box27702_6_gram49_run0_eq : (box27702_6_gram48_left.bind (run row27702Orientation.signs 32 0x42a7a2b142b021b0b490b263b062b26121603250a4b852b6a1b5618465b361b38493819390836083ba53645152b063b9a3b898b386b365b364b391b361b380b3ba5380b150b1b031)) = box27702_6_gram49_run0 := by decide +kernel

private def box27702_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram49_run0.bind (run row27702Orientation.signs 4 0x42a7a2b142b021b0))).map Grid.toRows)
private def box27702_6_gram49_run32 : Option (Grid 12) := box27702_6_gram49_run32Rows.map Grid.ofRows
private theorem box27702_6_gram49_run32_eq : (box27702_6_gram49_run0.bind (run row27702Orientation.signs 4 0x42a7a2b142b021b0)) = box27702_6_gram49_run32 := by decide +kernel

private theorem box27702_6_gram49_run : box27702_6_gram48_left.bind (run row27702Orientation.signs 36 0x42a7a2b142b021b0b490b263b062b26121603250a4b852b6a1b5618465b361b38493819390836083ba53645152b063b9a3b898b386b365b364b391b361b380b3ba5380b150b1b031) = box27702_6_gram49_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x42a7a2b142b021b0b490b263b062b26121603250a4b852b6a1b5618465b361b38493819390836083ba53645152b063b9a3b898b386b365b364b391b361b380b3ba5380b150b1b031 box27702_6_gram49_run0_eq (box27702_6_gram49_run32_eq)

def box27702_6_gram49 : Tree 12 := .close 36 0x42a7a2b142b021b0b490b263b062b26121603250a4b852b6a1b5618465b361b38493819390836083ba53645152b063b9a3b898b386b365b364b391b361b380b3ba5380b150b1b031
private theorem box27702_6_gram49_checked : box27702_6_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram49_run (by decide +kernel)

private def box27702_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram48_right.bind (run row27702Orientation.signs 32 0x329692a532a5a274a472a2b152b1b261526142b021b0b490a9b8a4b8a3b842a792b6a1b561b384939083b263ba53a953a2b1b26121b063b9a4b8a3b8a1b561b598b395b365b361b380b3ba5353b180b1b031))).map Grid.toRows)
private def box27702_6_gram50_run0 : Option (Grid 12) := box27702_6_gram50_run0Rows.map Grid.ofRows
private theorem box27702_6_gram50_run0_eq : (box27702_6_gram48_right.bind (run row27702Orientation.signs 32 0x329692a532a5a274a472a2b152b1b261526142b021b0b490a9b8a4b8a3b842a792b6a1b561b384939083b263ba53a953a2b1b26121b063b9a4b8a3b8a1b561b598b395b365b361b380b3ba5353b180b1b031)) = box27702_6_gram50_run0 := by decide +kernel

private def box27702_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram50_run0.bind (run row27702Orientation.signs 9 0x329692a532a5a274a472a2b152b1b2615261))).map Grid.toRows)
private def box27702_6_gram50_run32 : Option (Grid 12) := box27702_6_gram50_run32Rows.map Grid.ofRows
private theorem box27702_6_gram50_run32_eq : (box27702_6_gram50_run0.bind (run row27702Orientation.signs 9 0x329692a532a5a274a472a2b152b1b2615261)) = box27702_6_gram50_run32 := by decide +kernel

private theorem box27702_6_gram50_run : box27702_6_gram48_right.bind (run row27702Orientation.signs 41 0x329692a532a5a274a472a2b152b1b261526142b021b0b490a9b8a4b8a3b842a792b6a1b561b384939083b263ba53a953a2b1b26121b063b9a4b8a3b8a1b561b598b395b365b361b380b3ba5353b180b1b031) = box27702_6_gram50_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x329692a532a5a274a472a2b152b1b261526142b021b0b490a9b8a4b8a3b842a792b6a1b561b384939083b263ba53a953a2b1b26121b063b9a4b8a3b8a1b561b598b395b365b361b380b3ba5353b180b1b031 box27702_6_gram50_run0_eq (box27702_6_gram50_run32_eq)

def box27702_6_gram50 : Tree 12 := .close 41 0x329692a532a5a274a472a2b152b1b261526142b021b0b490a9b8a4b8a3b842a792b6a1b561b384939083b263ba53a953a2b1b26121b063b9a4b8a3b8a1b561b598b395b365b361b380b3ba5353b180b1b031
private theorem box27702_6_gram50_checked : box27702_6_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram50_run (by decide +kernel)

def box27702_6_gram48 : Tree 12 := .split 9 0x5341403180b4849384b154b143b1b041b031 3 11 (-115745819905985) box27702_6_gram49 box27702_6_gram50
private theorem box27702_6_gram48_checked : box27702_6_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram48_run box27702_6_gram48_left_eq box27702_6_gram48_right_eq box27702_6_gram49_checked box27702_6_gram50_checked

def box27702_6_gram46 : Tree 12 := .split 8 0x61b3549063b9a3b898b3ba5350b1b031 1 11 (73645499660436) box27702_6_gram47 box27702_6_gram48
private theorem box27702_6_gram46_checked : box27702_6_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram46_run box27702_6_gram46_left_eq box27702_6_gram46_right_eq box27702_6_gram47_checked box27702_6_gram48_checked

private def box27702_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram45_right.bind (run row27702Orientation.signs 32 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b2635263613285b13261213032108163613232612130321091b3326121b091b88563b26382638163321086b365b361b3849352b021b063b961b598b365b353b143b150b1b031))).map Grid.toRows)
private def box27702_6_gram51_run0 : Option (Grid 12) := box27702_6_gram51_run0Rows.map Grid.ofRows
private theorem box27702_6_gram51_run0_eq : (box27702_6_gram45_right.bind (run row27702Orientation.signs 32 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b2635263613285b13261213032108163613232612130321091b3326121b091b88563b26382638163321086b365b361b3849352b021b063b961b598b365b353b143b150b1b031)) = box27702_6_gram51_run0 := by decide +kernel

private def box27702_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram51_run0.bind (run row27702Orientation.signs 30 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b26352636132))).map Grid.toRows)
private def box27702_6_gram51_run32 : Option (Grid 12) := box27702_6_gram51_run32Rows.map Grid.ofRows
private theorem box27702_6_gram51_run32_eq : (box27702_6_gram51_run0.bind (run row27702Orientation.signs 30 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b26352636132)) = box27702_6_gram51_run32 := by decide +kernel

private theorem box27702_6_gram51_run : box27702_6_gram45_right.bind (run row27702Orientation.signs 62 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b2635263613285b13261213032108163613232612130321091b3326121b091b88563b26382638163321086b365b361b3849352b021b063b961b598b365b353b143b150b1b031) = box27702_6_gram51_run32 :=
  run_from_eq row27702Orientation.signs 32 30 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b2635263613285b13261213032108163613232612130321091b3326121b091b88563b26382638163321086b365b361b3849352b021b063b961b598b365b353b143b150b1b031 box27702_6_gram51_run0_eq (box27702_6_gram51_run32_eq)

private def box27702_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram51_run32 0 0 1 11 (73645499660436) false).map Grid.toRows)
private def box27702_6_gram51_left : Option (Grid 12) := box27702_6_gram51_leftRows.map Grid.ofRows
private theorem box27702_6_gram51_left_eq : splitChild? row27702Orientation.signs box27702_6_gram51_run32 0 0 1 11 (73645499660436) false = box27702_6_gram51_left := by decide +kernel

private def box27702_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram51_run32 0 0 1 11 (73645499660436) true).map Grid.toRows)
private def box27702_6_gram51_right : Option (Grid 12) := box27702_6_gram51_rightRows.map Grid.ofRows
private theorem box27702_6_gram51_right_eq : splitChild? row27702Orientation.signs box27702_6_gram51_run32 0 0 1 11 (73645499660436) true = box27702_6_gram51_right := by decide +kernel

private def box27702_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram51_left.bind (run row27702Orientation.signs 29 0xa274a253a472a352a2b152b142b132b15361b2612130a4b8a3b842a7a1b5ba8565b3a4b361b3ba53a253ba3285b184b153b143b152b132b1b261))).map Grid.toRows)
private def box27702_6_gram52_run0 : Option (Grid 12) := box27702_6_gram52_run0Rows.map Grid.ofRows
private theorem box27702_6_gram52_run0_eq : (box27702_6_gram51_left.bind (run row27702Orientation.signs 29 0xa274a253a472a352a2b152b142b132b15361b2612130a4b8a3b842a7a1b5ba8565b3a4b361b3ba53a253ba3285b184b153b143b152b132b1b261)) = box27702_6_gram52_run0 := by decide +kernel

private theorem box27702_6_gram52_run : box27702_6_gram51_left.bind (run row27702Orientation.signs 29 0xa274a253a472a352a2b152b142b132b15361b2612130a4b8a3b842a7a1b5ba8565b3a4b361b3ba53a253ba3285b184b153b143b152b132b1b261) = box27702_6_gram52_run0 :=
  box27702_6_gram52_run0_eq

def box27702_6_gram52 : Tree 12 := .close 29 0xa274a253a472a352a2b152b142b132b15361b2612130a4b8a3b842a7a1b5ba8565b3a4b361b3ba53a253ba3285b184b153b143b152b132b1b261
private theorem box27702_6_gram52_checked : box27702_6_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram52_run (by decide +kernel)

private def box27702_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram51_right.bind (run row27702Orientation.signs 32 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210a9b842a792b6a1b5a09592b3a472ba326132a2b182b152b142b1b26121303210a9b8a4b8a3b8a1b5ba85613285b184b154b150b182613261b031549021303210))).map Grid.toRows)
private def box27702_6_gram53_run0 : Option (Grid 12) := box27702_6_gram53_run0Rows.map Grid.ofRows
private theorem box27702_6_gram53_run0_eq : (box27702_6_gram51_right.bind (run row27702Orientation.signs 32 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210a9b842a792b6a1b5a09592b3a472ba326132a2b182b152b142b1b26121303210a9b8a4b8a3b8a1b5ba85613285b184b154b150b182613261b031549021303210)) = box27702_6_gram53_run0 := by decide +kernel

private def box27702_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram53_run0.bind (run row27702Orientation.signs 27 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210))).map Grid.toRows)
private def box27702_6_gram53_run32 : Option (Grid 12) := box27702_6_gram53_run32Rows.map Grid.ofRows
private theorem box27702_6_gram53_run32_eq : (box27702_6_gram53_run0.bind (run row27702Orientation.signs 27 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210)) = box27702_6_gram53_run32 := by decide +kernel

private theorem box27702_6_gram53_run : box27702_6_gram51_right.bind (run row27702Orientation.signs 59 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210a9b842a792b6a1b5a09592b3a472ba326132a2b182b152b142b1b26121303210a9b8a4b8a3b8a1b5ba85613285b184b154b150b182613261b031549021303210) = box27702_6_gram53_run32 :=
  run_from_eq row27702Orientation.signs 32 27 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210a9b842a792b6a1b5a09592b3a472ba326132a2b182b152b142b1b26121303210a9b8a4b8a3b8a1b5ba85613285b184b154b150b182613261b031549021303210 box27702_6_gram53_run0_eq (box27702_6_gram53_run32_eq)

def box27702_6_gram53 : Tree 12 := .close 59 0xa084a074a05480b38493a492b392a0927092a972a4729742b042904254b1a2b142b1b261924150414031b42184215421432121303210a9b842a792b6a1b5a09592b3a472ba326132a2b182b152b142b1b26121303210a9b8a4b8a3b8a1b5ba85613285b184b154b150b182613261b031549021303210
private theorem box27702_6_gram53_checked : box27702_6_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram53_run (by decide +kernel)

def box27702_6_gram51 : Tree 12 := .split 62 0x61323261502121303210a2b361323261213032106132326121303210613232612130321061323261213032106132326121303210ba85b2635263613285b13261213032108163613232612130321091b3326121b091b88563b26382638163321086b365b361b3849352b021b063b961b598b365b353b143b150b1b031 1 11 (73645499660436) box27702_6_gram52 box27702_6_gram53
private theorem box27702_6_gram51_checked : box27702_6_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram51_run box27702_6_gram51_left_eq box27702_6_gram51_right_eq box27702_6_gram52_checked box27702_6_gram53_checked

def box27702_6_gram45 : Tree 12 := .split 0 0x0 3 11 (-105676029396978) box27702_6_gram46 box27702_6_gram51
private theorem box27702_6_gram45_checked : box27702_6_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram45_run box27702_6_gram45_left_eq box27702_6_gram45_right_eq box27702_6_gram46_checked box27702_6_gram51_checked

private def box27702_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_6_gram54_run0 : Option (Grid 12) := box27702_6_gram54_run0Rows.map Grid.ofRows
private theorem box27702_6_gram54_run0_eq : (box27702_6_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_6_gram54_run0 := by decide +kernel

private theorem box27702_6_gram54_run : box27702_6_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_6_gram54_run0 :=
  box27702_6_gram54_run0_eq

private def box27702_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram54_run0 0 0 3 11 (-105676029396978) false).map Grid.toRows)
private def box27702_6_gram54_left : Option (Grid 12) := box27702_6_gram54_leftRows.map Grid.ofRows
private theorem box27702_6_gram54_left_eq : splitChild? row27702Orientation.signs box27702_6_gram54_run0 0 0 3 11 (-105676029396978) false = box27702_6_gram54_left := by decide +kernel

private def box27702_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram54_run0 0 0 3 11 (-105676029396978) true).map Grid.toRows)
private def box27702_6_gram54_right : Option (Grid 12) := box27702_6_gram54_rightRows.map Grid.ofRows
private theorem box27702_6_gram54_right_eq : splitChild? row27702Orientation.signs box27702_6_gram54_run0 0 0 3 11 (-105676029396978) true = box27702_6_gram54_right := by decide +kernel

private def box27702_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram54_left.bind (run row27702Orientation.signs 13 0x809152b665b3849386b963b9a3b8a6b598b365b391b3ba5343b1))).map Grid.toRows)
private def box27702_6_gram55_run0 : Option (Grid 12) := box27702_6_gram55_run0Rows.map Grid.ofRows
private theorem box27702_6_gram55_run0_eq : (box27702_6_gram54_left.bind (run row27702Orientation.signs 13 0x809152b665b3849386b963b9a3b8a6b598b365b391b3ba5343b1)) = box27702_6_gram55_run0 := by decide +kernel

private theorem box27702_6_gram55_run : box27702_6_gram54_left.bind (run row27702Orientation.signs 13 0x809152b665b3849386b963b9a3b8a6b598b365b391b3ba5343b1) = box27702_6_gram55_run0 :=
  box27702_6_gram55_run0_eq

private def box27702_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram55_run0 0 0 1 11 (95078056290220) false).map Grid.toRows)
private def box27702_6_gram55_left : Option (Grid 12) := box27702_6_gram55_leftRows.map Grid.ofRows
private theorem box27702_6_gram55_left_eq : splitChild? row27702Orientation.signs box27702_6_gram55_run0 0 0 1 11 (95078056290220) false = box27702_6_gram55_left := by decide +kernel

private def box27702_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram55_run0 0 0 1 11 (95078056290220) true).map Grid.toRows)
private def box27702_6_gram55_right : Option (Grid 12) := box27702_6_gram55_rightRows.map Grid.ofRows
private theorem box27702_6_gram55_right_eq : splitChild? row27702Orientation.signs box27702_6_gram55_run0 0 0 1 11 (95078056290220) true = box27702_6_gram55_right := by decide +kernel

private def box27702_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram55_left.bind (run row27702Orientation.signs 4 0x534154b150b1b031))).map Grid.toRows)
private def box27702_6_gram56_run0 : Option (Grid 12) := box27702_6_gram56_run0Rows.map Grid.ofRows
private theorem box27702_6_gram56_run0_eq : (box27702_6_gram55_left.bind (run row27702Orientation.signs 4 0x534154b150b1b031)) = box27702_6_gram56_run0 := by decide +kernel

private theorem box27702_6_gram56_run : box27702_6_gram55_left.bind (run row27702Orientation.signs 4 0x534154b150b1b031) = box27702_6_gram56_run0 :=
  box27702_6_gram56_run0_eq

private def box27702_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram56_run0 0 0 3 11 (-115745819905985) false).map Grid.toRows)
private def box27702_6_gram56_left : Option (Grid 12) := box27702_6_gram56_leftRows.map Grid.ofRows
private theorem box27702_6_gram56_left_eq : splitChild? row27702Orientation.signs box27702_6_gram56_run0 0 0 3 11 (-115745819905985) false = box27702_6_gram56_left := by decide +kernel

private def box27702_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram56_run0 0 0 3 11 (-115745819905985) true).map Grid.toRows)
private def box27702_6_gram56_right : Option (Grid 12) := box27702_6_gram56_rightRows.map Grid.ofRows
private theorem box27702_6_gram56_right_eq : splitChild? row27702Orientation.signs box27702_6_gram56_run0 0 0 3 11 (-115745819905985) true = box27702_6_gram56_right := by decide +kernel

private def box27702_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram56_left.bind (run row27702Orientation.signs 20 0x42a7a263a65342b032b0b2603210a4b8a3b821b665b361b3b49384936083ba5360b243b180b1b031))).map Grid.toRows)
private def box27702_6_gram57_run0 : Option (Grid 12) := box27702_6_gram57_run0Rows.map Grid.ofRows
private theorem box27702_6_gram57_run0_eq : (box27702_6_gram56_left.bind (run row27702Orientation.signs 20 0x42a7a263a65342b032b0b2603210a4b8a3b821b665b361b3b49384936083ba5360b243b180b1b031)) = box27702_6_gram57_run0 := by decide +kernel

private theorem box27702_6_gram57_run : box27702_6_gram56_left.bind (run row27702Orientation.signs 20 0x42a7a263a65342b032b0b2603210a4b8a3b821b665b361b3b49384936083ba5360b243b180b1b031) = box27702_6_gram57_run0 :=
  box27702_6_gram57_run0_eq

def box27702_6_gram57 : Tree 12 := .close 20 0x42a7a263a65342b032b0b2603210a4b8a3b821b665b361b3b49384936083ba5360b243b180b1b031
private theorem box27702_6_gram57_checked : box27702_6_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram57_run (by decide +kernel)

private def box27702_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram56_right.bind (run row27702Orientation.signs 32 0x42a7a263a253a2b142b0529021903210a4b892b6b263a653b062b261b4902160914065b361b3849390836083526186b963b952b6a1b5618498b365b364b361b380b3ba53))).map Grid.toRows)
private def box27702_6_gram58_run0 : Option (Grid 12) := box27702_6_gram58_run0Rows.map Grid.ofRows
private theorem box27702_6_gram58_run0_eq : (box27702_6_gram56_right.bind (run row27702Orientation.signs 32 0x42a7a263a253a2b142b0529021903210a4b892b6b263a653b062b261b4902160914065b361b3849390836083526186b963b952b6a1b5618498b365b364b361b380b3ba53)) = box27702_6_gram58_run0 := by decide +kernel

private def box27702_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram58_run0.bind (run row27702Orientation.signs 2 0x42a7a263))).map Grid.toRows)
private def box27702_6_gram58_run32 : Option (Grid 12) := box27702_6_gram58_run32Rows.map Grid.ofRows
private theorem box27702_6_gram58_run32_eq : (box27702_6_gram58_run0.bind (run row27702Orientation.signs 2 0x42a7a263)) = box27702_6_gram58_run32 := by decide +kernel

private theorem box27702_6_gram58_run : box27702_6_gram56_right.bind (run row27702Orientation.signs 34 0x42a7a263a253a2b142b0529021903210a4b892b6b263a653b062b261b4902160914065b361b3849390836083526186b963b952b6a1b5618498b365b364b361b380b3ba53) = box27702_6_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x42a7a263a253a2b142b0529021903210a4b892b6b263a653b062b261b4902160914065b361b3849390836083526186b963b952b6a1b5618498b365b364b361b380b3ba53 box27702_6_gram58_run0_eq (box27702_6_gram58_run32_eq)

def box27702_6_gram58 : Tree 12 := .close 34 0x42a7a263a253a2b142b0529021903210a4b892b6b263a653b062b261b4902160914065b361b3849390836083526186b963b952b6a1b5618498b365b364b361b380b3ba53
private theorem box27702_6_gram58_checked : box27702_6_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram58_run (by decide +kernel)

def box27702_6_gram56 : Tree 12 := .split 4 0x534154b150b1b031 3 11 (-115745819905985) box27702_6_gram57 box27702_6_gram58
private theorem box27702_6_gram56_checked : box27702_6_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram56_run box27702_6_gram56_left_eq box27702_6_gram56_right_eq box27702_6_gram57_checked box27702_6_gram58_checked

private def box27702_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram55_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b263ba53534132b0b490b2603250521060b9a4b88493908360b254b143b180b150b1b041b031))).map Grid.toRows)
private def box27702_6_gram59_run0 : Option (Grid 12) := box27702_6_gram59_run0Rows.map Grid.ofRows
private theorem box27702_6_gram59_run0_eq : (box27702_6_gram55_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b263ba53534132b0b490b2603250521060b9a4b88493908360b254b143b180b150b1b041b031)) = box27702_6_gram59_run0 := by decide +kernel

private theorem box27702_6_gram59_run : box27702_6_gram55_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b263ba53534132b0b490b2603250521060b9a4b88493908360b254b143b180b150b1b041b031) = box27702_6_gram59_run0 :=
  box27702_6_gram59_run0_eq

def box27702_6_gram59 : Tree 12 := .close 22 0xb42042a7a2b3b263ba53534132b0b490b2603250521060b9a4b88493908360b254b143b180b150b1b041b031
private theorem box27702_6_gram59_checked : box27702_6_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram59_run (by decide +kernel)

def box27702_6_gram55 : Tree 12 := .split 13 0x809152b665b3849386b963b9a3b8a6b598b365b391b3ba5343b1 1 11 (95078056290220) box27702_6_gram56 box27702_6_gram59
private theorem box27702_6_gram55_checked : box27702_6_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram55_run box27702_6_gram55_left_eq box27702_6_gram55_right_eq box27702_6_gram56_checked box27702_6_gram59_checked

private def box27702_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram54_right.bind (run row27702Orientation.signs 5 0x65b361b363b9a9b898b3))).map Grid.toRows)
private def box27702_6_gram60_run0 : Option (Grid 12) := box27702_6_gram60_run0Rows.map Grid.ofRows
private theorem box27702_6_gram60_run0_eq : (box27702_6_gram54_right.bind (run row27702Orientation.signs 5 0x65b361b363b9a9b898b3)) = box27702_6_gram60_run0 := by decide +kernel

private theorem box27702_6_gram60_run : box27702_6_gram54_right.bind (run row27702Orientation.signs 5 0x65b361b363b9a9b898b3) = box27702_6_gram60_run0 :=
  box27702_6_gram60_run0_eq

private def box27702_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram60_run0 0 0 1 11 (95078056290220) false).map Grid.toRows)
private def box27702_6_gram60_left : Option (Grid 12) := box27702_6_gram60_leftRows.map Grid.ofRows
private theorem box27702_6_gram60_left_eq : splitChild? row27702Orientation.signs box27702_6_gram60_run0 0 0 1 11 (95078056290220) false = box27702_6_gram60_left := by decide +kernel

private def box27702_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram60_run0 0 0 1 11 (95078056290220) true).map Grid.toRows)
private def box27702_6_gram60_right : Option (Grid 12) := box27702_6_gram60_rightRows.map Grid.ofRows
private theorem box27702_6_gram60_right_eq : splitChild? row27702Orientation.signs box27702_6_gram60_run0 0 0 1 11 (95078056290220) true = box27702_6_gram60_right := by decide +kernel

private def box27702_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram60_left.bind (run row27702Orientation.signs 16 0xb263321021b0b263b2615261321061b565b3534121b09140a6b554b143b1b031))).map Grid.toRows)
private def box27702_6_gram61_run0 : Option (Grid 12) := box27702_6_gram61_run0Rows.map Grid.ofRows
private theorem box27702_6_gram61_run0_eq : (box27702_6_gram60_left.bind (run row27702Orientation.signs 16 0xb263321021b0b263b2615261321061b565b3534121b09140a6b554b143b1b031)) = box27702_6_gram61_run0 := by decide +kernel

private theorem box27702_6_gram61_run : box27702_6_gram60_left.bind (run row27702Orientation.signs 16 0xb263321021b0b263b2615261321061b565b3534121b09140a6b554b143b1b031) = box27702_6_gram61_run0 :=
  box27702_6_gram61_run0_eq

private def box27702_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram61_run0 0 0 3 11 (-95606238887972) false).map Grid.toRows)
private def box27702_6_gram61_left : Option (Grid 12) := box27702_6_gram61_leftRows.map Grid.ofRows
private theorem box27702_6_gram61_left_eq : splitChild? row27702Orientation.signs box27702_6_gram61_run0 0 0 3 11 (-95606238887972) false = box27702_6_gram61_left := by decide +kernel

private def box27702_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram61_run0 0 0 3 11 (-95606238887972) true).map Grid.toRows)
private def box27702_6_gram61_right : Option (Grid 12) := box27702_6_gram61_rightRows.map Grid.ofRows
private theorem box27702_6_gram61_right_eq : splitChild? row27702Orientation.signs box27702_6_gram61_run0 0 0 3 11 (-95606238887972) true = box27702_6_gram61_right := by decide +kernel

private def box27702_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram61_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a472a2b152b142b021b03210a4b842a78493b263a263ba53a653a2b121b0321063b932b9a4b8a3b892b6a1b5ba8598b385b365b384938563ba5353b143b1b03121b0))).map Grid.toRows)
private def box27702_6_gram62_run0 : Option (Grid 12) := box27702_6_gram62_run0Rows.map Grid.ofRows
private theorem box27702_6_gram62_run0_eq : (box27702_6_gram61_left.bind (run row27702Orientation.signs 32 0x32a552a4a274a472a2b152b142b021b03210a4b842a78493b263a263ba53a653a2b121b0321063b932b9a4b8a3b892b6a1b5ba8598b385b365b384938563ba5353b143b1b03121b0)) = box27702_6_gram62_run0 := by decide +kernel

private def box27702_6_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram62_run0.bind (run row27702Orientation.signs 4 0x32a552a4a274a472))).map Grid.toRows)
private def box27702_6_gram62_run32 : Option (Grid 12) := box27702_6_gram62_run32Rows.map Grid.ofRows
private theorem box27702_6_gram62_run32_eq : (box27702_6_gram62_run0.bind (run row27702Orientation.signs 4 0x32a552a4a274a472)) = box27702_6_gram62_run32 := by decide +kernel

private theorem box27702_6_gram62_run : box27702_6_gram61_left.bind (run row27702Orientation.signs 36 0x32a552a4a274a472a2b152b142b021b03210a4b842a78493b263a263ba53a653a2b121b0321063b932b9a4b8a3b892b6a1b5ba8598b385b365b384938563ba5353b143b1b03121b0) = box27702_6_gram62_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x32a552a4a274a472a2b152b142b021b03210a4b842a78493b263a263ba53a653a2b121b0321063b932b9a4b8a3b892b6a1b5ba8598b385b365b384938563ba5353b143b1b03121b0 box27702_6_gram62_run0_eq (box27702_6_gram62_run32_eq)

def box27702_6_gram62 : Tree 12 := .close 36 0x32a552a4a274a472a2b152b142b021b03210a4b842a78493b263a263ba53a653a2b121b0321063b932b9a4b8a3b892b6a1b5ba8598b385b365b384938563ba5353b143b1b03121b0
private theorem box27702_6_gram62_checked : box27702_6_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram62_run (by decide +kernel)

private def box27702_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram61_right.bind (run row27702Orientation.signs 32 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b021b0a490321086b963b9a9b8a3b8a1b5a0b5a095ba85a98598b386b395b385b365b3a2b391b381b361b380b38563b2638263ba53905353b132b150b1b03121b0))).map Grid.toRows)
private def box27702_6_gram63_run0 : Option (Grid 12) := box27702_6_gram63_run0Rows.map Grid.ofRows
private theorem box27702_6_gram63_run0_eq : (box27702_6_gram61_right.bind (run row27702Orientation.signs 32 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b021b0a490321086b963b9a9b8a3b8a1b5a0b5a095ba85a98598b386b395b385b365b3a2b391b381b361b380b38563b2638263ba53905353b132b150b1b03121b0)) = box27702_6_gram63_run0 := by decide +kernel

private def box27702_6_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram63_run0.bind (run row27702Orientation.signs 29 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b0))).map Grid.toRows)
private def box27702_6_gram63_run32 : Option (Grid 12) := box27702_6_gram63_run32Rows.map Grid.ofRows
private theorem box27702_6_gram63_run32_eq : (box27702_6_gram63_run0.bind (run row27702Orientation.signs 29 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b0)) = box27702_6_gram63_run32 := by decide +kernel

private theorem box27702_6_gram63_run : box27702_6_gram61_right.bind (run row27702Orientation.signs 61 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b021b0a490321086b963b9a9b8a3b8a1b5a0b5a095ba85a98598b386b395b385b365b3a2b391b381b361b380b38563b2638263ba53905353b132b150b1b03121b0) = box27702_6_gram63_run32 :=
  run_from_eq row27702Orientation.signs 32 29 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b021b0a490321086b963b9a9b8a3b8a1b5a0b5a095ba85a98598b386b395b385b365b3a2b391b381b361b380b38563b2638263ba53905353b132b150b1b03121b0 box27702_6_gram63_run0_eq (box27702_6_gram63_run32_eq)

def box27702_6_gram63 : Tree 12 := .close 61 0xa074a0927092a472974242b1924140314321a49021303210a9b842a7a095ba8592b38563b263ba539053a082a47243918091a2818261326142b021b0a490321086b963b9a9b8a3b8a1b5a0b5a095ba85a98598b386b395b385b365b3a2b391b381b361b380b38563b2638263ba53905353b132b150b1b03121b0
private theorem box27702_6_gram63_checked : box27702_6_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram63_run (by decide +kernel)

def box27702_6_gram61 : Tree 12 := .split 16 0xb263321021b0b263b2615261321061b565b3534121b09140a6b554b143b1b031 3 11 (-95606238887972) box27702_6_gram62 box27702_6_gram63
private theorem box27702_6_gram61_checked : box27702_6_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram61_run box27702_6_gram61_left_eq box27702_6_gram61_right_eq box27702_6_gram62_checked box27702_6_gram63_checked

private def box27702_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram60_right.bind (run row27702Orientation.signs 10 0x80915341a6b5a1b591b384b154b143b1ba81b041))).map Grid.toRows)
private def box27702_6_gram64_run0 : Option (Grid 12) := box27702_6_gram64_run0Rows.map Grid.ofRows
private theorem box27702_6_gram64_run0_eq : (box27702_6_gram60_right.bind (run row27702Orientation.signs 10 0x80915341a6b5a1b591b384b154b143b1ba81b041)) = box27702_6_gram64_run0 := by decide +kernel

private theorem box27702_6_gram64_run : box27702_6_gram60_right.bind (run row27702Orientation.signs 10 0x80915341a6b5a1b591b384b154b143b1ba81b041) = box27702_6_gram64_run0 :=
  box27702_6_gram64_run0_eq

private def box27702_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram64_run0 0 0 3 11 (-95606238887972) false).map Grid.toRows)
private def box27702_6_gram64_left : Option (Grid 12) := box27702_6_gram64_leftRows.map Grid.ofRows
private theorem box27702_6_gram64_left_eq : splitChild? row27702Orientation.signs box27702_6_gram64_run0 0 0 3 11 (-95606238887972) false = box27702_6_gram64_left := by decide +kernel

private def box27702_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram64_run0 0 0 3 11 (-95606238887972) true).map Grid.toRows)
private def box27702_6_gram64_right : Option (Grid 12) := box27702_6_gram64_rightRows.map Grid.ofRows
private theorem box27702_6_gram64_right_eq : splitChild? row27702Orientation.signs box27702_6_gram64_run0 0 0 3 11 (-95606238887972) true = box27702_6_gram64_right := by decide +kernel

private def box27702_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram64_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b665b3b263ba53b261b4909140321061b38493908321b063b9a3b861b598b365b391b380b3ba5343b180b1b031))).map Grid.toRows)
private def box27702_6_gram65_run0 : Option (Grid 12) := box27702_6_gram65_run0Rows.map Grid.ofRows
private theorem box27702_6_gram65_run0_eq : (box27702_6_gram64_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b665b3b263ba53b261b4909140321061b38493908321b063b9a3b861b598b365b391b380b3ba5343b180b1b031)) = box27702_6_gram65_run0 := by decide +kernel

private theorem box27702_6_gram65_run : box27702_6_gram64_left.bind (run row27702Orientation.signs 31 0x42a7a263a653a2b142b032b02190a4b892b665b3b263ba53b261b4909140321061b38493908321b063b9a3b861b598b365b391b380b3ba5343b180b1b031) = box27702_6_gram65_run0 :=
  box27702_6_gram65_run0_eq

def box27702_6_gram65 : Tree 12 := .close 31 0x42a7a263a653a2b142b032b02190a4b892b665b3b263ba53b261b4909140321061b38493908321b063b9a3b861b598b365b391b380b3ba5343b180b1b031
private theorem box27702_6_gram65_checked : box27702_6_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram65_run (by decide +kernel)

private def box27702_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram64_right.bind (run row27702Orientation.signs 32 0xb2a4ba84a274a47284b1a2b142b021b0b240b42042a7ba858563a2b1b26121b0a4b8ba8586b365b361b384938563b263b26121b086b963b961b598b386b365b3b031))).map Grid.toRows)
private def box27702_6_gram66_run0 : Option (Grid 12) := box27702_6_gram66_run0Rows.map Grid.ofRows
private theorem box27702_6_gram66_run0_eq : (box27702_6_gram64_right.bind (run row27702Orientation.signs 32 0xb2a4ba84a274a47284b1a2b142b021b0b240b42042a7ba858563a2b1b26121b0a4b8ba8586b365b361b384938563b263b26121b086b963b961b598b386b365b3b031)) = box27702_6_gram66_run0 := by decide +kernel

private def box27702_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram66_run0.bind (run row27702Orientation.signs 1 0xb2a4))).map Grid.toRows)
private def box27702_6_gram66_run32 : Option (Grid 12) := box27702_6_gram66_run32Rows.map Grid.ofRows
private theorem box27702_6_gram66_run32_eq : (box27702_6_gram66_run0.bind (run row27702Orientation.signs 1 0xb2a4)) = box27702_6_gram66_run32 := by decide +kernel

private theorem box27702_6_gram66_run : box27702_6_gram64_right.bind (run row27702Orientation.signs 33 0xb2a4ba84a274a47284b1a2b142b021b0b240b42042a7ba858563a2b1b26121b0a4b8ba8586b365b361b384938563b263b26121b086b963b961b598b386b365b3b031) = box27702_6_gram66_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0xb2a4ba84a274a47284b1a2b142b021b0b240b42042a7ba858563a2b1b26121b0a4b8ba8586b365b361b384938563b263b26121b086b963b961b598b386b365b3b031 box27702_6_gram66_run0_eq (box27702_6_gram66_run32_eq)

def box27702_6_gram66 : Tree 12 := .close 33 0xb2a4ba84a274a47284b1a2b142b021b0b240b42042a7ba858563a2b1b26121b0a4b8ba8586b365b361b384938563b263b26121b086b963b961b598b386b365b3b031
private theorem box27702_6_gram66_checked : box27702_6_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram66_run (by decide +kernel)

def box27702_6_gram64 : Tree 12 := .split 10 0x80915341a6b5a1b591b384b154b143b1ba81b041 3 11 (-95606238887972) box27702_6_gram65 box27702_6_gram66
private theorem box27702_6_gram64_checked : box27702_6_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram64_run box27702_6_gram64_left_eq box27702_6_gram64_right_eq box27702_6_gram65_checked box27702_6_gram66_checked

def box27702_6_gram60 : Tree 12 := .split 5 0x65b361b363b9a9b898b3 1 11 (95078056290220) box27702_6_gram61 box27702_6_gram64
private theorem box27702_6_gram60_checked : box27702_6_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram60_run box27702_6_gram60_left_eq box27702_6_gram60_right_eq box27702_6_gram61_checked box27702_6_gram64_checked

def box27702_6_gram54 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-105676029396978) box27702_6_gram55 box27702_6_gram60
private theorem box27702_6_gram54_checked : box27702_6_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram54_run box27702_6_gram54_left_eq box27702_6_gram54_right_eq box27702_6_gram55_checked box27702_6_gram60_checked

def box27702_6_gram44 : Tree 12 := .split 3 0x63b9a3b8ba53 1 11 (84361777975328) box27702_6_gram45 box27702_6_gram54
theorem box27702_6_gram44_checked : box27702_6_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram44_run box27702_6_gram44_left_eq box27702_6_gram44_right_eq box27702_6_gram45_checked box27702_6_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram374_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_10_gram392_run0 : Option (Grid 12) := box12112_10_gram392_run0Rows.map Grid.ofRows
private theorem box12112_10_gram392_run0_eq : (box12112_10_gram374_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_10_gram392_run0 := by decide +kernel

private theorem box12112_10_gram392_run : box12112_10_gram374_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_10_gram392_run0 :=
  box12112_10_gram392_run0_eq

private def box12112_10_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram392_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram392_left : Option (Grid 12) := box12112_10_gram392_leftRows.map Grid.ofRows
private theorem box12112_10_gram392_left_eq : splitChild? row12112Orientation.signs box12112_10_gram392_run0 0 0 3 6 (37516303597493) false = box12112_10_gram392_left := by decide +kernel

private def box12112_10_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram392_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram392_right : Option (Grid 12) := box12112_10_gram392_rightRows.map Grid.ofRows
private theorem box12112_10_gram392_right_eq : splitChild? row12112Orientation.signs box12112_10_gram392_run0 0 0 3 6 (37516303597493) true = box12112_10_gram392_right := by decide +kernel

private theorem box12112_10_gram393_run : box12112_10_gram392_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram392_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram392_left

private def box12112_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram392_left 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram393_left : Option (Grid 12) := box12112_10_gram393_leftRows.map Grid.ofRows
private theorem box12112_10_gram393_left_eq : splitChild? row12112Orientation.signs box12112_10_gram392_left 0 0 2 8 (-135756195730785) false = box12112_10_gram393_left := by decide +kernel

private def box12112_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram392_left 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram393_right : Option (Grid 12) := box12112_10_gram393_rightRows.map Grid.ofRows
private theorem box12112_10_gram393_right_eq : splitChild? row12112Orientation.signs box12112_10_gram392_left 0 0 2 8 (-135756195730785) true = box12112_10_gram393_right := by decide +kernel

private def box12112_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram393_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_10_gram394_run0 : Option (Grid 12) := box12112_10_gram394_run0Rows.map Grid.ofRows
private theorem box12112_10_gram394_run0_eq : (box12112_10_gram393_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_10_gram394_run0 := by decide +kernel

private theorem box12112_10_gram394_run : box12112_10_gram393_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_10_gram394_run0 :=
  box12112_10_gram394_run0_eq

private def box12112_10_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram394_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram394_left : Option (Grid 12) := box12112_10_gram394_leftRows.map Grid.ofRows
private theorem box12112_10_gram394_left_eq : splitChild? row12112Orientation.signs box12112_10_gram394_run0 0 0 2 3 (62956043410817) false = box12112_10_gram394_left := by decide +kernel

private def box12112_10_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram394_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram394_right : Option (Grid 12) := box12112_10_gram394_rightRows.map Grid.ofRows
private theorem box12112_10_gram394_right_eq : splitChild? row12112Orientation.signs box12112_10_gram394_run0 0 0 2 3 (62956043410817) true = box12112_10_gram394_right := by decide +kernel

private def box12112_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram394_left.bind (run row12112Orientation.signs 32 0x9183817371b293629271b1a57285b563b263b372b172b32175bab1a57285b563b263b37275327132a7217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_10_gram395_run0 : Option (Grid 12) := box12112_10_gram395_run0Rows.map Grid.ofRows
private theorem box12112_10_gram395_run0_eq : (box12112_10_gram394_left.bind (run row12112Orientation.signs 32 0x9183817371b293629271b1a57285b563b263b372b172b32175bab1a57285b563b263b37275327132a7217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_10_gram395_run0 := by decide +kernel

private def box12112_10_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram395_run0.bind (run row12112Orientation.signs 10 0x9183817371b293629271b1a57285b563b263b372))).map Grid.toRows)
private def box12112_10_gram395_run32 : Option (Grid 12) := box12112_10_gram395_run32Rows.map Grid.ofRows
private theorem box12112_10_gram395_run32_eq : (box12112_10_gram395_run0.bind (run row12112Orientation.signs 10 0x9183817371b293629271b1a57285b563b263b372)) = box12112_10_gram395_run32 := by decide +kernel

private theorem box12112_10_gram395_run : box12112_10_gram394_left.bind (run row12112Orientation.signs 42 0x9183817371b293629271b1a57285b563b263b372b172b32175bab1a57285b563b263b37275327132a7217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_10_gram395_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x9183817371b293629271b1a57285b563b263b372b172b32175bab1a57285b563b263b37275327132a7217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_10_gram395_run0_eq (box12112_10_gram395_run32_eq)

def box12112_10_gram395 : Tree 12 := .close 42 0x9183817371b293629271b1a57285b563b263b372b172b32175bab1a57285b563b263b37275327132a7217285b263b372a25175217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_10_gram395_checked : box12112_10_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram394_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram395_run (by decide +kernel)

private def box12112_10_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram394_right.bind (run row12112Orientation.signs 12 0x803282969271728391837183936281528632813292712130))).map Grid.toRows)
private def box12112_10_gram396_run0 : Option (Grid 12) := box12112_10_gram396_run0Rows.map Grid.ofRows
private theorem box12112_10_gram396_run0_eq : (box12112_10_gram394_right.bind (run row12112Orientation.signs 12 0x803282969271728391837183936281528632813292712130)) = box12112_10_gram396_run0 := by decide +kernel

private theorem box12112_10_gram396_run : box12112_10_gram394_right.bind (run row12112Orientation.signs 12 0x803282969271728391837183936281528632813292712130) = box12112_10_gram396_run0 :=
  box12112_10_gram396_run0_eq

def box12112_10_gram396 : Tree 12 := .close 12 0x803282969271728391837183936281528632813292712130
private theorem box12112_10_gram396_checked : box12112_10_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram396_run (by decide +kernel)

def box12112_10_gram394 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62956043410817) box12112_10_gram395 box12112_10_gram396
private theorem box12112_10_gram394_checked : box12112_10_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram394_run box12112_10_gram394_left_eq box12112_10_gram394_right_eq box12112_10_gram395_checked box12112_10_gram396_checked

private theorem box12112_10_gram397_run : box12112_10_gram393_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram393_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram393_right

private def box12112_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram393_right 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram397_left : Option (Grid 12) := box12112_10_gram397_leftRows.map Grid.ofRows
private theorem box12112_10_gram397_left_eq : splitChild? row12112Orientation.signs box12112_10_gram393_right 0 0 2 3 (62956043410817) false = box12112_10_gram397_left := by decide +kernel

private def box12112_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram393_right 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram397_right : Option (Grid 12) := box12112_10_gram397_rightRows.map Grid.ofRows
private theorem box12112_10_gram397_right_eq : splitChild? row12112Orientation.signs box12112_10_gram393_right 0 0 2 3 (62956043410817) true = box12112_10_gram397_right := by decide +kernel

private def box12112_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram397_left.bind (run row12112Orientation.signs 7 0x7283b16286528152653251322130))).map Grid.toRows)
private def box12112_10_gram398_run0 : Option (Grid 12) := box12112_10_gram398_run0Rows.map Grid.ofRows
private theorem box12112_10_gram398_run0_eq : (box12112_10_gram397_left.bind (run row12112Orientation.signs 7 0x7283b16286528152653251322130)) = box12112_10_gram398_run0 := by decide +kernel

private theorem box12112_10_gram398_run : box12112_10_gram397_left.bind (run row12112Orientation.signs 7 0x7283b16286528152653251322130) = box12112_10_gram398_run0 :=
  box12112_10_gram398_run0_eq

private def box12112_10_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram398_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram398_left : Option (Grid 12) := box12112_10_gram398_leftRows.map Grid.ofRows
private theorem box12112_10_gram398_left_eq : splitChild? row12112Orientation.signs box12112_10_gram398_run0 0 0 3 6 (25494626666839) false = box12112_10_gram398_left := by decide +kernel

private def box12112_10_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram398_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram398_right : Option (Grid 12) := box12112_10_gram398_rightRows.map Grid.ofRows
private theorem box12112_10_gram398_right_eq : splitChild? row12112Orientation.signs box12112_10_gram398_run0 0 0 3 6 (25494626666839) true = box12112_10_gram398_right := by decide +kernel

private def box12112_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram398_left.bind (run row12112Orientation.signs 4 0x72637683b2636132))).map Grid.toRows)
private def box12112_10_gram399_run0 : Option (Grid 12) := box12112_10_gram399_run0Rows.map Grid.ofRows
private theorem box12112_10_gram399_run0_eq : (box12112_10_gram398_left.bind (run row12112Orientation.signs 4 0x72637683b2636132)) = box12112_10_gram399_run0 := by decide +kernel

private theorem box12112_10_gram399_run : box12112_10_gram398_left.bind (run row12112Orientation.signs 4 0x72637683b2636132) = box12112_10_gram399_run0 :=
  box12112_10_gram399_run0_eq

private def box12112_10_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram399_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram399_left : Option (Grid 12) := box12112_10_gram399_leftRows.map Grid.ofRows
private theorem box12112_10_gram399_left_eq : splitChild? row12112Orientation.signs box12112_10_gram399_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram399_left := by decide +kernel

private def box12112_10_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram399_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram399_right : Option (Grid 12) := box12112_10_gram399_rightRows.map Grid.ofRows
private theorem box12112_10_gram399_right_eq : splitChild? row12112Orientation.signs box12112_10_gram399_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram399_right := by decide +kernel

private def box12112_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram399_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1949183b563b263b37293628132713292717283))).map Grid.toRows)
private def box12112_10_gram400_run0 : Option (Grid 12) := box12112_10_gram400_run0Rows.map Grid.ofRows
private theorem box12112_10_gram400_run0_eq : (box12112_10_gram399_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1949183b563b263b37293628132713292717283)) = box12112_10_gram400_run0 := by decide +kernel

private theorem box12112_10_gram400_run : box12112_10_gram399_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1949183b563b263b37293628132713292717283) = box12112_10_gram400_run0 :=
  box12112_10_gram400_run0_eq

def box12112_10_gram400 : Tree 12 := .close 12 0x21b7b1a5a1949183b563b263b37293628132713292717283
private theorem box12112_10_gram400_checked : box12112_10_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram400_run (by decide +kernel)

private def box12112_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram399_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_10_gram401_run0 : Option (Grid 12) := box12112_10_gram401_run0Rows.map Grid.ofRows
private theorem box12112_10_gram401_run0_eq : (box12112_10_gram399_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_10_gram401_run0 := by decide +kernel

private theorem box12112_10_gram401_run : box12112_10_gram399_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_10_gram401_run0 :=
  box12112_10_gram401_run0_eq

def box12112_10_gram401 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_10_gram401_checked : box12112_10_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram401_run (by decide +kernel)

def box12112_10_gram399 : Tree 12 := .split 4 0x72637683b2636132 2 8 (-124078931581475) box12112_10_gram400 box12112_10_gram401
private theorem box12112_10_gram399_checked : box12112_10_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram399_run box12112_10_gram399_left_eq box12112_10_gram399_right_eq box12112_10_gram400_checked box12112_10_gram401_checked

private def box12112_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram398_right.bind (run row12112Orientation.signs 32 0x21969286918691a486b3b873b372a1528132a2b19271b321b1a5a194b563b26391638163b372b17293628632b13292718673b263b372763271327283b263b37272857563b263768365326132))).map Grid.toRows)
private def box12112_10_gram402_run0 : Option (Grid 12) := box12112_10_gram402_run0Rows.map Grid.ofRows
private theorem box12112_10_gram402_run0_eq : (box12112_10_gram398_right.bind (run row12112Orientation.signs 32 0x21969286918691a486b3b873b372a1528132a2b19271b321b1a5a194b563b26391638163b372b17293628632b13292718673b263b372763271327283b263b37272857563b263768365326132)) = box12112_10_gram402_run0 := by decide +kernel

private def box12112_10_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram402_run0.bind (run row12112Orientation.signs 6 0x21969286918691a486b3b873))).map Grid.toRows)
private def box12112_10_gram402_run32 : Option (Grid 12) := box12112_10_gram402_run32Rows.map Grid.ofRows
private theorem box12112_10_gram402_run32_eq : (box12112_10_gram402_run0.bind (run row12112Orientation.signs 6 0x21969286918691a486b3b873)) = box12112_10_gram402_run32 := by decide +kernel

private theorem box12112_10_gram402_run : box12112_10_gram398_right.bind (run row12112Orientation.signs 38 0x21969286918691a486b3b873b372a1528132a2b19271b321b1a5a194b563b26391638163b372b17293628632b13292718673b263b372763271327283b263b37272857563b263768365326132) = box12112_10_gram402_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21969286918691a486b3b873b372a1528132a2b19271b321b1a5a194b563b26391638163b372b17293628632b13292718673b263b372763271327283b263b37272857563b263768365326132 box12112_10_gram402_run0_eq (box12112_10_gram402_run32_eq)

def box12112_10_gram402 : Tree 12 := .close 38 0x21969286918691a486b3b873b372a1528132a2b19271b321b1a5a194b563b26391638163b372b17293628632b13292718673b263b372763271327283b263b37272857563b263768365326132
private theorem box12112_10_gram402_checked : box12112_10_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram402_run (by decide +kernel)

def box12112_10_gram398 : Tree 12 := .split 7 0x7283b16286528152653251322130 3 6 (25494626666839) box12112_10_gram399 box12112_10_gram402
private theorem box12112_10_gram398_checked : box12112_10_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram398_run box12112_10_gram398_left_eq box12112_10_gram398_right_eq box12112_10_gram399_checked box12112_10_gram402_checked

private def box12112_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram397_right.bind (run row12112Orientation.signs 12 0x927172857521728575217283b16286528132613251322130))).map Grid.toRows)
private def box12112_10_gram403_run0 : Option (Grid 12) := box12112_10_gram403_run0Rows.map Grid.ofRows
private theorem box12112_10_gram403_run0_eq : (box12112_10_gram397_right.bind (run row12112Orientation.signs 12 0x927172857521728575217283b16286528132613251322130)) = box12112_10_gram403_run0 := by decide +kernel

private theorem box12112_10_gram403_run : box12112_10_gram397_right.bind (run row12112Orientation.signs 12 0x927172857521728575217283b16286528132613251322130) = box12112_10_gram403_run0 :=
  box12112_10_gram403_run0_eq

private def box12112_10_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram403_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram403_left : Option (Grid 12) := box12112_10_gram403_leftRows.map Grid.ofRows
private theorem box12112_10_gram403_left_eq : splitChild? row12112Orientation.signs box12112_10_gram403_run0 0 0 3 6 (25494626666839) false = box12112_10_gram403_left := by decide +kernel

private def box12112_10_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram403_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram403_right : Option (Grid 12) := box12112_10_gram403_rightRows.map Grid.ofRows
private theorem box12112_10_gram403_right_eq : splitChild? row12112Orientation.signs box12112_10_gram403_run0 0 0 3 6 (25494626666839) true = box12112_10_gram403_right := by decide +kernel

private def box12112_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram403_left.bind (run row12112Orientation.signs 32 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183b263726381638063b372869076837263806386907683806393628690806392719071869070639071a19476839183b26370639362906286327632653261326032))).map Grid.toRows)
private def box12112_10_gram404_run0 : Option (Grid 12) := box12112_10_gram404_run0Rows.map Grid.ofRows
private theorem box12112_10_gram404_run0_eq : (box12112_10_gram403_left.bind (run row12112Orientation.signs 32 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183b263726381638063b372869076837263806386907683806393628690806392719071869070639071a19476839183b26370639362906286327632653261326032)) = box12112_10_gram404_run0 := by decide +kernel

private def box12112_10_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram404_run0.bind (run row12112Orientation.signs 32 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183))).map Grid.toRows)
private def box12112_10_gram404_run32 : Option (Grid 12) := box12112_10_gram404_run32Rows.map Grid.ofRows
private theorem box12112_10_gram404_run32_eq : (box12112_10_gram404_run0.bind (run row12112Orientation.signs 32 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183)) = box12112_10_gram404_run32 := by decide +kernel

private def box12112_10_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram404_run32.bind (run row12112Orientation.signs 22 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b263))).map Grid.toRows)
private def box12112_10_gram404_run64 : Option (Grid 12) := box12112_10_gram404_run64Rows.map Grid.ofRows
private theorem box12112_10_gram404_run64_eq : (box12112_10_gram404_run32.bind (run row12112Orientation.signs 22 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b263)) = box12112_10_gram404_run64 := by decide +kernel

private theorem box12112_10_gram404_run : box12112_10_gram403_left.bind (run row12112Orientation.signs 86 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183b263726381638063b372869076837263806386907683806393628690806392719071869070639071a19476839183b26370639362906286327632653261326032) = box12112_10_gram404_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183b263726381638063b372869076837263806386907683806393628690806392719071869070639071a19476839183b26370639362906286327632653261326032 box12112_10_gram404_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183 box12112_10_gram404_run32_eq (box12112_10_gram404_run64_eq))

private def box12112_10_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram404_run64 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram404_left : Option (Grid 12) := box12112_10_gram404_leftRows.map Grid.ofRows
private theorem box12112_10_gram404_left_eq : splitChild? row12112Orientation.signs box12112_10_gram404_run64 0 0 2 8 (-124078931581475) false = box12112_10_gram404_left := by decide +kernel

private def box12112_10_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram404_run64 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram404_right : Option (Grid 12) := box12112_10_gram404_rightRows.map Grid.ofRows
private theorem box12112_10_gram404_right_eq : splitChild? row12112Orientation.signs box12112_10_gram404_run64 0 0 2 8 (-124078931581475) true = box12112_10_gram404_right := by decide +kernel

private def box12112_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram404_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5b563b2636582b372b172a1528632a2b1b3218690))).map Grid.toRows)
private def box12112_10_gram405_run0 : Option (Grid 12) := box12112_10_gram405_run0Rows.map Grid.ofRows
private theorem box12112_10_gram405_run0_eq : (box12112_10_gram404_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5b563b2636582b372b172a1528632a2b1b3218690)) = box12112_10_gram405_run0 := by decide +kernel

private theorem box12112_10_gram405_run : box12112_10_gram404_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5b563b2636582b372b172a1528632a2b1b3218690) = box12112_10_gram405_run0 :=
  box12112_10_gram405_run0_eq

def box12112_10_gram405 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5b563b2636582b372b172a1528632a2b1b3218690
private theorem box12112_10_gram405_checked : box12112_10_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram405_run (by decide +kernel)

private def box12112_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram404_right.bind (run row12112Orientation.signs 14 0xa1b2b1a2a1525132a2b1a25151bab563b2635382b372b172a152a2b1))).map Grid.toRows)
private def box12112_10_gram406_run0 : Option (Grid 12) := box12112_10_gram406_run0Rows.map Grid.ofRows
private theorem box12112_10_gram406_run0_eq : (box12112_10_gram404_right.bind (run row12112Orientation.signs 14 0xa1b2b1a2a1525132a2b1a25151bab563b2635382b372b172a152a2b1)) = box12112_10_gram406_run0 := by decide +kernel

private theorem box12112_10_gram406_run : box12112_10_gram404_right.bind (run row12112Orientation.signs 14 0xa1b2b1a2a1525132a2b1a25151bab563b2635382b372b172a152a2b1) = box12112_10_gram406_run0 :=
  box12112_10_gram406_run0_eq

def box12112_10_gram406 : Tree 12 := .close 14 0xa1b2b1a2a1525132a2b1a25151bab563b2635382b372b172a152a2b1
private theorem box12112_10_gram406_checked : box12112_10_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram406_run (by decide +kernel)

def box12112_10_gram404 : Tree 12 := .split 86 0xb1a5b563b2638063b372b172a1527132a2b19071b3218690b1a5b563b26372638063b372b17271327683b2637263b37286907683b26372638063b372907186907683b26372638063b37271329071869076839183b26372638063b37293627132927190718690768391837183b263726381638063b372869076837263806386907683806393628690806392719071869070639071a19476839183b26370639362906286327632653261326032 2 8 (-124078931581475) box12112_10_gram405 box12112_10_gram406
private theorem box12112_10_gram404_checked : box12112_10_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram404_run box12112_10_gram404_left_eq box12112_10_gram404_right_eq box12112_10_gram405_checked box12112_10_gram406_checked

private def box12112_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram403_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372b263b372b263b372b263b372a721b263b372a251a1949183b26393626532))).map Grid.toRows)
private def box12112_10_gram407_run0 : Option (Grid 12) := box12112_10_gram407_run0Rows.map Grid.ofRows
private theorem box12112_10_gram407_run0_eq : (box12112_10_gram403_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372b263b372b263b372b263b372a721b263b372a251a1949183b26393626532)) = box12112_10_gram407_run0 := by decide +kernel

private def box12112_10_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram407_run0.bind (run row12112Orientation.signs 18 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175ba))).map Grid.toRows)
private def box12112_10_gram407_run32 : Option (Grid 12) := box12112_10_gram407_run32Rows.map Grid.ofRows
private theorem box12112_10_gram407_run32_eq : (box12112_10_gram407_run0.bind (run row12112Orientation.signs 18 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175ba)) = box12112_10_gram407_run32 := by decide +kernel

private theorem box12112_10_gram407_run : box12112_10_gram403_right.bind (run row12112Orientation.signs 50 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372b263b372b263b372b263b372a721b263b372a251a1949183b26393626532) = box12112_10_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372b263b372b263b372b263b372a721b263b372a251a1949183b26393626532 box12112_10_gram407_run0_eq (box12112_10_gram407_run32_eq)

def box12112_10_gram407 : Tree 12 := .close 50 0xa1b2b1a2b172a1527132a2b1a25151bab1a57285b563b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372b263b372b263b372b263b372a721b263b372a251a1949183b26393626532
private theorem box12112_10_gram407_checked : box12112_10_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram407_run (by decide +kernel)

def box12112_10_gram403 : Tree 12 := .split 12 0x927172857521728575217283b16286528132613251322130 3 6 (25494626666839) box12112_10_gram404 box12112_10_gram407
private theorem box12112_10_gram403_checked : box12112_10_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram403_run box12112_10_gram403_left_eq box12112_10_gram403_right_eq box12112_10_gram404_checked box12112_10_gram407_checked

def box12112_10_gram397 : Tree 12 := .split 0 0x0 2 3 (62956043410817) box12112_10_gram398 box12112_10_gram403
private theorem box12112_10_gram397_checked : box12112_10_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram393_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram397_run box12112_10_gram397_left_eq box12112_10_gram397_right_eq box12112_10_gram398_checked box12112_10_gram403_checked

def box12112_10_gram393 : Tree 12 := .split 0 0x0 2 8 (-135756195730785) box12112_10_gram394 box12112_10_gram397
private theorem box12112_10_gram393_checked : box12112_10_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram393_run box12112_10_gram393_left_eq box12112_10_gram393_right_eq box12112_10_gram394_checked box12112_10_gram397_checked

private def box12112_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram392_right.bind (run row12112Orientation.signs 3 0x7563b1657683))).map Grid.toRows)
private def box12112_10_gram408_run0 : Option (Grid 12) := box12112_10_gram408_run0Rows.map Grid.ofRows
private theorem box12112_10_gram408_run0_eq : (box12112_10_gram392_right.bind (run row12112Orientation.signs 3 0x7563b1657683)) = box12112_10_gram408_run0 := by decide +kernel

private theorem box12112_10_gram408_run : box12112_10_gram392_right.bind (run row12112Orientation.signs 3 0x7563b1657683) = box12112_10_gram408_run0 :=
  box12112_10_gram408_run0_eq

private def box12112_10_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram408_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram408_left : Option (Grid 12) := box12112_10_gram408_leftRows.map Grid.ofRows
private theorem box12112_10_gram408_left_eq : splitChild? row12112Orientation.signs box12112_10_gram408_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram408_left := by decide +kernel

private def box12112_10_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram408_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram408_right : Option (Grid 12) := box12112_10_gram408_rightRows.map Grid.ofRows
private theorem box12112_10_gram408_right_eq : splitChild? row12112Orientation.signs box12112_10_gram408_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram408_right := by decide +kernel

private def box12112_10_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram408_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283))).map Grid.toRows)
private def box12112_10_gram409_run0 : Option (Grid 12) := box12112_10_gram409_run0Rows.map Grid.ofRows
private theorem box12112_10_gram409_run0_eq : (box12112_10_gram408_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283)) = box12112_10_gram409_run0 := by decide +kernel

private theorem box12112_10_gram409_run : box12112_10_gram408_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283) = box12112_10_gram409_run0 :=
  box12112_10_gram409_run0_eq

private def box12112_10_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram409_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram409_left : Option (Grid 12) := box12112_10_gram409_leftRows.map Grid.ofRows
private theorem box12112_10_gram409_left_eq : splitChild? row12112Orientation.signs box12112_10_gram409_run0 0 0 2 3 (62956043410817) false = box12112_10_gram409_left := by decide +kernel

private def box12112_10_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram409_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram409_right : Option (Grid 12) := box12112_10_gram409_rightRows.map Grid.ofRows
private theorem box12112_10_gram409_right_eq : splitChild? row12112Orientation.signs box12112_10_gram409_run0 0 0 2 3 (62956043410817) true = box12112_10_gram409_right := by decide +kernel

private def box12112_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram409_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_10_gram410_run0 : Option (Grid 12) := box12112_10_gram410_run0Rows.map Grid.ofRows
private theorem box12112_10_gram410_run0_eq : (box12112_10_gram409_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130)) = box12112_10_gram410_run0 := by decide +kernel

private theorem box12112_10_gram410_run : box12112_10_gram409_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130) = box12112_10_gram410_run0 :=
  box12112_10_gram410_run0_eq

def box12112_10_gram410 : Tree 12 := .close 31 0x51bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130
private theorem box12112_10_gram410_checked : box12112_10_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram410_run (by decide +kernel)

private def box12112_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram409_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a19472839183718393628152753265328132513292712130))).map Grid.toRows)
private def box12112_10_gram411_run0 : Option (Grid 12) := box12112_10_gram411_run0Rows.map Grid.ofRows
private theorem box12112_10_gram411_run0_eq : (box12112_10_gram409_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a19472839183718393628152753265328132513292712130)) = box12112_10_gram411_run0 := by decide +kernel

private theorem box12112_10_gram411_run : box12112_10_gram409_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a19472839183718393628152753265328132513292712130) = box12112_10_gram411_run0 :=
  box12112_10_gram411_run0_eq

def box12112_10_gram411 : Tree 12 := .close 26 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a19472839183718393628152753265328132513292712130
private theorem box12112_10_gram411_checked : box12112_10_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram411_run (by decide +kernel)

def box12112_10_gram409 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283 2 3 (62956043410817) box12112_10_gram410 box12112_10_gram411
private theorem box12112_10_gram409_checked : box12112_10_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram409_run box12112_10_gram409_left_eq box12112_10_gram409_right_eq box12112_10_gram410_checked box12112_10_gram411_checked

private def box12112_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram408_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_10_gram412_run0 : Option (Grid 12) := box12112_10_gram412_run0Rows.map Grid.ofRows
private theorem box12112_10_gram412_run0_eq : (box12112_10_gram408_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_10_gram412_run0 := by decide +kernel

private theorem box12112_10_gram412_run : box12112_10_gram408_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_10_gram412_run0 :=
  box12112_10_gram412_run0_eq

private def box12112_10_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram412_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram412_left : Option (Grid 12) := box12112_10_gram412_leftRows.map Grid.ofRows
private theorem box12112_10_gram412_left_eq : splitChild? row12112Orientation.signs box12112_10_gram412_run0 0 0 2 3 (62956043410817) false = box12112_10_gram412_left := by decide +kernel

private def box12112_10_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram412_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram412_right : Option (Grid 12) := box12112_10_gram412_rightRows.map Grid.ofRows
private theorem box12112_10_gram412_right_eq : splitChild? row12112Orientation.signs box12112_10_gram412_run0 0 0 2 3 (62956043410817) true = box12112_10_gram412_right := by decide +kernel

private def box12112_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram412_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130))).map Grid.toRows)
private def box12112_10_gram413_run0 : Option (Grid 12) := box12112_10_gram413_run0Rows.map Grid.ofRows
private theorem box12112_10_gram413_run0_eq : (box12112_10_gram412_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130)) = box12112_10_gram413_run0 := by decide +kernel

private theorem box12112_10_gram413_run : box12112_10_gram412_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130) = box12112_10_gram413_run0 :=
  box12112_10_gram413_run0_eq

private def box12112_10_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram413_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram413_left : Option (Grid 12) := box12112_10_gram413_leftRows.map Grid.ofRows
private theorem box12112_10_gram413_left_eq : splitChild? row12112Orientation.signs box12112_10_gram413_run0 0 0 3 6 (49537980528146) false = box12112_10_gram413_left := by decide +kernel

private def box12112_10_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram413_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram413_right : Option (Grid 12) := box12112_10_gram413_rightRows.map Grid.ofRows
private theorem box12112_10_gram413_right_eq : splitChild? row12112Orientation.signs box12112_10_gram413_run0 0 0 3 6 (49537980528146) true = box12112_10_gram413_right := by decide +kernel

private def box12112_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram413_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372713272837285a194756391626132))).map Grid.toRows)
private def box12112_10_gram414_run0 : Option (Grid 12) := box12112_10_gram414_run0Rows.map Grid.ofRows
private theorem box12112_10_gram414_run0_eq : (box12112_10_gram413_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372713272837285a194756391626132)) = box12112_10_gram414_run0 := by decide +kernel

private theorem box12112_10_gram414_run : box12112_10_gram413_left.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372713272837285a194756391626132) = box12112_10_gram414_run0 :=
  box12112_10_gram414_run0_eq

def box12112_10_gram414 : Tree 12 := .close 12 0x21b7b1a5b563b263b372713272837285a194756391626132
private theorem box12112_10_gram414_checked : box12112_10_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram414_run (by decide +kernel)

private def box12112_10_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram413_right.bind (run row12112Orientation.signs 18 0x32b77283b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_10_gram415_run0 : Option (Grid 12) := box12112_10_gram415_run0Rows.map Grid.ofRows
private theorem box12112_10_gram415_run0_eq : (box12112_10_gram413_right.bind (run row12112Orientation.signs 18 0x32b77283b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132)) = box12112_10_gram415_run0 := by decide +kernel

private theorem box12112_10_gram415_run : box12112_10_gram413_right.bind (run row12112Orientation.signs 18 0x32b77283b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132) = box12112_10_gram415_run0 :=
  box12112_10_gram415_run0_eq

def box12112_10_gram415 : Tree 12 := .close 18 0x32b77283b2637263b372b321b1a57285a1947683b5637563b263b37291626532b1326132
private theorem box12112_10_gram415_checked : box12112_10_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram413_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram415_run (by decide +kernel)

def box12112_10_gram413 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130 3 6 (49537980528146) box12112_10_gram414 box12112_10_gram415
private theorem box12112_10_gram413_checked : box12112_10_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram413_run box12112_10_gram413_left_eq box12112_10_gram413_right_eq box12112_10_gram414_checked box12112_10_gram415_checked

private def box12112_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram412_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575217285728371837563b263815265328132513292712130))).map Grid.toRows)
private def box12112_10_gram416_run0 : Option (Grid 12) := box12112_10_gram416_run0Rows.map Grid.ofRows
private theorem box12112_10_gram416_run0_eq : (box12112_10_gram412_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575217285728371837563b263815265328132513292712130)) = box12112_10_gram416_run0 := by decide +kernel

private theorem box12112_10_gram416_run : box12112_10_gram412_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575217285728371837563b263815265328132513292712130) = box12112_10_gram416_run0 :=
  box12112_10_gram416_run0_eq

private def box12112_10_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram416_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram416_left : Option (Grid 12) := box12112_10_gram416_leftRows.map Grid.ofRows
private theorem box12112_10_gram416_left_eq : splitChild? row12112Orientation.signs box12112_10_gram416_run0 0 0 3 6 (49537980528146) false = box12112_10_gram416_left := by decide +kernel

private def box12112_10_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram416_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram416_right : Option (Grid 12) := box12112_10_gram416_rightRows.map Grid.ofRows
private theorem box12112_10_gram416_right_eq : splitChild? row12112Orientation.signs box12112_10_gram416_run0 0 0 3 6 (49537980528146) true = box12112_10_gram416_right := by decide +kernel

private def box12112_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram416_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293629271b321b1a5a1949183b563b263b372b172936292719183b263b37293626532))).map Grid.toRows)
private def box12112_10_gram417_run0 : Option (Grid 12) := box12112_10_gram417_run0Rows.map Grid.ofRows
private theorem box12112_10_gram417_run0_eq : (box12112_10_gram416_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293629271b321b1a5a1949183b563b263b372b172936292719183b263b37293626532)) = box12112_10_gram417_run0 := by decide +kernel

private def box12112_10_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram417_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321))).map Grid.toRows)
private def box12112_10_gram417_run32 : Option (Grid 12) := box12112_10_gram417_run32Rows.map Grid.ofRows
private theorem box12112_10_gram417_run32_eq : (box12112_10_gram417_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321)) = box12112_10_gram417_run32 := by decide +kernel

private def box12112_10_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram417_run32.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321))).map Grid.toRows)
private def box12112_10_gram417_run64 : Option (Grid 12) := box12112_10_gram417_run64Rows.map Grid.ofRows
private theorem box12112_10_gram417_run64_eq : (box12112_10_gram417_run32.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321)) = box12112_10_gram417_run64 := by decide +kernel

private theorem box12112_10_gram417_run : box12112_10_gram416_left.bind (run row12112Orientation.signs 93 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293629271b321b1a5a1949183b563b263b372b172936292719183b263b37293626532) = box12112_10_gram417_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293629271b321b1a5a1949183b563b263b372b172936292719183b263b37293626532 box12112_10_gram417_run0_eq (run_from_eq row12112Orientation.signs 32 29 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321 box12112_10_gram417_run32_eq (box12112_10_gram417_run64_eq))

private def box12112_10_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram417_run64 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram417_left : Option (Grid 12) := box12112_10_gram417_leftRows.map Grid.ofRows
private theorem box12112_10_gram417_left_eq : splitChild? row12112Orientation.signs box12112_10_gram417_run64 0 0 2 8 (-124078931581475) false = box12112_10_gram417_left := by decide +kernel

private def box12112_10_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram417_run64 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram417_right : Option (Grid 12) := box12112_10_gram417_rightRows.map Grid.ofRows
private theorem box12112_10_gram417_right_eq : splitChild? row12112Orientation.signs box12112_10_gram417_run64 0 0 2 8 (-124078931581475) true = box12112_10_gram417_right := by decide +kernel

private def box12112_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram417_left.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_10_gram418_run0 : Option (Grid 12) := box12112_10_gram418_run0Rows.map Grid.ofRows
private theorem box12112_10_gram418_run0_eq : (box12112_10_gram417_left.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_10_gram418_run0 := by decide +kernel

private theorem box12112_10_gram418_run : box12112_10_gram417_left.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251) = box12112_10_gram418_run0 :=
  box12112_10_gram418_run0_eq

def box12112_10_gram418 : Tree 12 := .close 4 0xb1a2a152a2b1a251
private theorem box12112_10_gram418_checked : box12112_10_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram418_run (by decide +kernel)

private def box12112_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram417_right.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_10_gram419_run0 : Option (Grid 12) := box12112_10_gram419_run0Rows.map Grid.ofRows
private theorem box12112_10_gram419_run0_eq : (box12112_10_gram417_right.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_10_gram419_run0 := by decide +kernel

private theorem box12112_10_gram419_run : box12112_10_gram417_right.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251) = box12112_10_gram419_run0 :=
  box12112_10_gram419_run0_eq

def box12112_10_gram419 : Tree 12 := .close 4 0xb1a2a152a2b1a251
private theorem box12112_10_gram419_checked : box12112_10_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram419_run (by decide +kernel)

def box12112_10_gram417 : Tree 12 := .split 93 0x51bab1a5a1949183815251bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172a152a2b1b321b1a5a1949183b563b263b372b17293629271b321b1a5a1949183b563b263b372b172936292719183b263b37293626532 2 8 (-124078931581475) box12112_10_gram418 box12112_10_gram419
private theorem box12112_10_gram417_checked : box12112_10_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram417_run box12112_10_gram417_left_eq box12112_10_gram417_right_eq box12112_10_gram418_checked box12112_10_gram419_checked

private def box12112_10_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram416_right.bind (run row12112Orientation.signs 13 0xb1a2a25151baa152a2b1b1a5a194b563b263b172916265326132))).map Grid.toRows)
private def box12112_10_gram420_run0 : Option (Grid 12) := box12112_10_gram420_run0Rows.map Grid.ofRows
private theorem box12112_10_gram420_run0_eq : (box12112_10_gram416_right.bind (run row12112Orientation.signs 13 0xb1a2a25151baa152a2b1b1a5a194b563b263b172916265326132)) = box12112_10_gram420_run0 := by decide +kernel

private theorem box12112_10_gram420_run : box12112_10_gram416_right.bind (run row12112Orientation.signs 13 0xb1a2a25151baa152a2b1b1a5a194b563b263b172916265326132) = box12112_10_gram420_run0 :=
  box12112_10_gram420_run0_eq

def box12112_10_gram420 : Tree 12 := .close 13 0xb1a2a25151baa152a2b1b1a5a194b563b263b172916265326132
private theorem box12112_10_gram420_checked : box12112_10_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram416_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram420_run (by decide +kernel)

def box12112_10_gram416 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372728575217285728371837563b263815265328132513292712130 3 6 (49537980528146) box12112_10_gram417 box12112_10_gram420
private theorem box12112_10_gram416_checked : box12112_10_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram412_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram416_run box12112_10_gram416_left_eq box12112_10_gram416_right_eq box12112_10_gram417_checked box12112_10_gram420_checked

def box12112_10_gram412 : Tree 12 := .split 2 0x91727285 2 3 (62956043410817) box12112_10_gram413 box12112_10_gram416
private theorem box12112_10_gram412_checked : box12112_10_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram408_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram412_run box12112_10_gram412_left_eq box12112_10_gram412_right_eq box12112_10_gram413_checked box12112_10_gram416_checked

def box12112_10_gram408 : Tree 12 := .split 3 0x7563b1657683 2 8 (-135756195730785) box12112_10_gram409 box12112_10_gram412
private theorem box12112_10_gram408_checked : box12112_10_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram408_run box12112_10_gram408_left_eq box12112_10_gram408_right_eq box12112_10_gram409_checked box12112_10_gram412_checked

def box12112_10_gram392 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (37516303597493) box12112_10_gram393 box12112_10_gram408
theorem box12112_10_gram392_checked : box12112_10_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram392_run box12112_10_gram392_left_eq box12112_10_gram392_right_eq box12112_10_gram393_checked box12112_10_gram408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

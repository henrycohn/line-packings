module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram277_run : box12112_29_gram276_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram276_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram276_left

private def box12112_29_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_left 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram277_left : Option (Grid 12) := box12112_29_gram277_leftRows.map Grid.ofRows
private theorem box12112_29_gram277_left_eq : splitChild? row12112Orientation.signs box12112_29_gram276_left 0 0 2 3 (41425312911852) false = box12112_29_gram277_left := by decide +kernel

private def box12112_29_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_left 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram277_right : Option (Grid 12) := box12112_29_gram277_rightRows.map Grid.ofRows
private theorem box12112_29_gram277_right_eq : splitChild? row12112Orientation.signs box12112_29_gram276_left 0 0 2 3 (41425312911852) true = box12112_29_gram277_right := by decide +kernel

private def box12112_29_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram277_left.bind (run row12112Orientation.signs 8 0x72857532728575637632728365322130))).map Grid.toRows)
private def box12112_29_gram278_run0 : Option (Grid 12) := box12112_29_gram278_run0Rows.map Grid.ofRows
private theorem box12112_29_gram278_run0_eq : (box12112_29_gram277_left.bind (run row12112Orientation.signs 8 0x72857532728575637632728365322130)) = box12112_29_gram278_run0 := by decide +kernel

private theorem box12112_29_gram278_run : box12112_29_gram277_left.bind (run row12112Orientation.signs 8 0x72857532728575637632728365322130) = box12112_29_gram278_run0 :=
  box12112_29_gram278_run0_eq

private def box12112_29_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram278_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram278_left : Option (Grid 12) := box12112_29_gram278_leftRows.map Grid.ofRows
private theorem box12112_29_gram278_left_eq : splitChild? row12112Orientation.signs box12112_29_gram278_run0 0 0 3 6 (9634827184666) false = box12112_29_gram278_left := by decide +kernel

private def box12112_29_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram278_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram278_right : Option (Grid 12) := box12112_29_gram278_rightRows.map Grid.ofRows
private theorem box12112_29_gram278_right_eq : splitChild? row12112Orientation.signs box12112_29_gram278_run0 0 0 3 6 (9634827184666) true = box12112_29_gram278_right := by decide +kernel

private theorem box12112_29_gram279_run : box12112_29_gram278_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram278_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram278_left

private def box12112_29_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram278_left 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram279_left : Option (Grid 12) := box12112_29_gram279_leftRows.map Grid.ofRows
private theorem box12112_29_gram279_left_eq : splitChild? row12112Orientation.signs box12112_29_gram278_left 0 0 2 8 (-153078703905424) false = box12112_29_gram279_left := by decide +kernel

private def box12112_29_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram278_left 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram279_right : Option (Grid 12) := box12112_29_gram279_rightRows.map Grid.ofRows
private theorem box12112_29_gram279_right_eq : splitChild? row12112Orientation.signs box12112_29_gram278_left 0 0 2 8 (-153078703905424) true = box12112_29_gram279_right := by decide +kernel

private def box12112_29_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram279_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37291727285b165b26375327132b3877283b86350828632))).map Grid.toRows)
private def box12112_29_gram280_run0 : Option (Grid 12) := box12112_29_gram280_run0Rows.map Grid.ofRows
private theorem box12112_29_gram280_run0_eq : (box12112_29_gram279_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37291727285b165b26375327132b3877283b86350828632)) = box12112_29_gram280_run0 := by decide +kernel

private theorem box12112_29_gram280_run : box12112_29_gram279_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37291727285b165b26375327132b3877283b86350828632) = box12112_29_gram280_run0 :=
  box12112_29_gram280_run0_eq

private def box12112_29_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram280_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram280_left : Option (Grid 12) := box12112_29_gram280_leftRows.map Grid.ofRows
private theorem box12112_29_gram280_left_eq : splitChild? row12112Orientation.signs box12112_29_gram280_run0 0 0 2 3 (35376218787846) false = box12112_29_gram280_left := by decide +kernel

private def box12112_29_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram280_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram280_right : Option (Grid 12) := box12112_29_gram280_rightRows.map Grid.ofRows
private theorem box12112_29_gram280_right_eq : splitChild? row12112Orientation.signs box12112_29_gram280_run0 0 0 2 3 (35376218787846) true = box12112_29_gram280_right := by decide +kernel

private def box12112_29_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram280_left.bind (run row12112Orientation.signs 7 0xa8b57283b863b563865265322130))).map Grid.toRows)
private def box12112_29_gram281_run0 : Option (Grid 12) := box12112_29_gram281_run0Rows.map Grid.ofRows
private theorem box12112_29_gram281_run0_eq : (box12112_29_gram280_left.bind (run row12112Orientation.signs 7 0xa8b57283b863b563865265322130)) = box12112_29_gram281_run0 := by decide +kernel

private theorem box12112_29_gram281_run : box12112_29_gram280_left.bind (run row12112Orientation.signs 7 0xa8b57283b863b563865265322130) = box12112_29_gram281_run0 :=
  box12112_29_gram281_run0_eq

private def box12112_29_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram281_run0 0 0 3 6 (3761456756494) false).map Grid.toRows)
private def box12112_29_gram281_left : Option (Grid 12) := box12112_29_gram281_leftRows.map Grid.ofRows
private theorem box12112_29_gram281_left_eq : splitChild? row12112Orientation.signs box12112_29_gram281_run0 0 0 3 6 (3761456756494) false = box12112_29_gram281_left := by decide +kernel

private def box12112_29_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram281_run0 0 0 3 6 (3761456756494) true).map Grid.toRows)
private def box12112_29_gram281_right : Option (Grid 12) := box12112_29_gram281_rightRows.map Grid.ofRows
private theorem box12112_29_gram281_right_eq : splitChild? row12112Orientation.signs box12112_29_gram281_run0 0 0 3 6 (3761456756494) true = box12112_29_gram281_right := by decide +kernel

private def box12112_29_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram281_left.bind (run row12112Orientation.signs 8 0xb132b032a085b263b372506261326032))).map Grid.toRows)
private def box12112_29_gram282_run0 : Option (Grid 12) := box12112_29_gram282_run0Rows.map Grid.ofRows
private theorem box12112_29_gram282_run0_eq : (box12112_29_gram281_left.bind (run row12112Orientation.signs 8 0xb132b032a085b263b372506261326032)) = box12112_29_gram282_run0 := by decide +kernel

private theorem box12112_29_gram282_run : box12112_29_gram281_left.bind (run row12112Orientation.signs 8 0xb132b032a085b263b372506261326032) = box12112_29_gram282_run0 :=
  box12112_29_gram282_run0_eq

private def box12112_29_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram282_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram282_left : Option (Grid 12) := box12112_29_gram282_leftRows.map Grid.ofRows
private theorem box12112_29_gram282_left_eq : splitChild? row12112Orientation.signs box12112_29_gram282_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram282_left := by decide +kernel

private def box12112_29_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram282_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram282_right : Option (Grid 12) := box12112_29_gram282_rightRows.map Grid.ofRows
private theorem box12112_29_gram282_right_eq : splitChild? row12112Orientation.signs box12112_29_gram282_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram282_right := by decide +kernel

private def box12112_29_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram282_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b3729172653271329286728575837283816353828632))).map Grid.toRows)
private def box12112_29_gram283_run0 : Option (Grid 12) := box12112_29_gram283_run0Rows.map Grid.ofRows
private theorem box12112_29_gram283_run0_eq : (box12112_29_gram282_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b3729172653271329286728575837283816353828632)) = box12112_29_gram283_run0 := by decide +kernel

private theorem box12112_29_gram283_run : box12112_29_gram282_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b3729172653271329286728575837283816353828632) = box12112_29_gram283_run0 :=
  box12112_29_gram283_run0_eq

def box12112_29_gram283 : Tree 12 := .close 19 0x51baa1b8a8b5b1a5a194b5635163b872b3729172653271329286728575837283816353828632
private theorem box12112_29_gram283_checked : box12112_29_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram283_run (by decide +kernel)

private def box12112_29_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram282_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a15051baa0b8a8b5b1a5a194b563b1635163b063b872b372917265327132928672838163538280628632))).map Grid.toRows)
private def box12112_29_gram284_run0 : Option (Grid 12) := box12112_29_gram284_run0Rows.map Grid.ofRows
private theorem box12112_29_gram284_run0_eq : (box12112_29_gram282_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a15051baa0b8a8b5b1a5a194b563b1635163b063b872b372917265327132928672838163538280628632)) = box12112_29_gram284_run0 := by decide +kernel

private theorem box12112_29_gram284_run : box12112_29_gram282_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a15051baa0b8a8b5b1a5a194b563b1635163b063b872b372917265327132928672838163538280628632) = box12112_29_gram284_run0 :=
  box12112_29_gram284_run0_eq

def box12112_29_gram284 : Tree 12 := .close 24 0x51baa1b8b1a5a15051baa0b8a8b5b1a5a194b563b1635163b063b872b372917265327132928672838163538280628632
private theorem box12112_29_gram284_checked : box12112_29_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram284_run (by decide +kernel)

def box12112_29_gram282 : Tree 12 := .split 8 0xb132b032a085b263b372506261326032 2 8 (-158703775689132) box12112_29_gram283 box12112_29_gram284
private theorem box12112_29_gram282_checked : box12112_29_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram282_run box12112_29_gram282_left_eq box12112_29_gram282_right_eq box12112_29_gram283_checked box12112_29_gram284_checked

private def box12112_29_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram281_right.bind (run row12112Orientation.signs 21 0xb063b263b372b263b372b263b372b263b372b263b3727285a0857563b263506286527632653261326032))).map Grid.toRows)
private def box12112_29_gram285_run0 : Option (Grid 12) := box12112_29_gram285_run0Rows.map Grid.ofRows
private theorem box12112_29_gram285_run0_eq : (box12112_29_gram281_right.bind (run row12112Orientation.signs 21 0xb063b263b372b263b372b263b372b263b372b263b3727285a0857563b263506286527632653261326032)) = box12112_29_gram285_run0 := by decide +kernel

private theorem box12112_29_gram285_run : box12112_29_gram281_right.bind (run row12112Orientation.signs 21 0xb063b263b372b263b372b263b372b263b372b263b3727285a0857563b263506286527632653261326032) = box12112_29_gram285_run0 :=
  box12112_29_gram285_run0_eq

private def box12112_29_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram285_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram285_left : Option (Grid 12) := box12112_29_gram285_leftRows.map Grid.ofRows
private theorem box12112_29_gram285_left_eq : splitChild? row12112Orientation.signs box12112_29_gram285_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram285_left := by decide +kernel

private def box12112_29_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram285_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram285_right : Option (Grid 12) := box12112_29_gram285_rightRows.map Grid.ofRows
private theorem box12112_29_gram285_right_eq : splitChild? row12112Orientation.signs box12112_29_gram285_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram285_right := by decide +kernel

private def box12112_29_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram285_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b56391726532a150a0b89286a8b5b56381635163538250828062b8328632b132))).map Grid.toRows)
private def box12112_29_gram286_run0 : Option (Grid 12) := box12112_29_gram286_run0Rows.map Grid.ofRows
private theorem box12112_29_gram286_run0_eq : (box12112_29_gram285_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b56391726532a150a0b89286a8b5b56381635163538250828062b8328632b132)) = box12112_29_gram286_run0 := by decide +kernel

private theorem box12112_29_gram286_run : box12112_29_gram285_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b56391726532a150a0b89286a8b5b56381635163538250828062b8328632b132) = box12112_29_gram286_run0 :=
  box12112_29_gram286_run0_eq

def box12112_29_gram286 : Tree 12 := .close 21 0x51baa1b8a8b5b1a5a194b56391726532a150a0b89286a8b5b56381635163538250828062b8328632b132
private theorem box12112_29_gram286_checked : box12112_29_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram286_run (by decide +kernel)

private def box12112_29_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram285_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b863b563b372a152b132a2b8a8b5a194b863b563b2635163b37291726532713292867283816353828632))).map Grid.toRows)
private def box12112_29_gram287_run0 : Option (Grid 12) := box12112_29_gram287_run0Rows.map Grid.ofRows
private theorem box12112_29_gram287_run0_eq : (box12112_29_gram285_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b863b563b372a152b132a2b8a8b5a194b863b563b2635163b37291726532713292867283816353828632)) = box12112_29_gram287_run0 := by decide +kernel

private theorem box12112_29_gram287_run : box12112_29_gram285_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b863b563b372a152b132a2b8a8b5a194b863b563b2635163b37291726532713292867283816353828632) = box12112_29_gram287_run0 :=
  box12112_29_gram287_run0_eq

def box12112_29_gram287 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5b863b563b372a152b132a2b8a8b5a194b863b563b2635163b37291726532713292867283816353828632
private theorem box12112_29_gram287_checked : box12112_29_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram287_run (by decide +kernel)

def box12112_29_gram285 : Tree 12 := .split 21 0xb063b263b372b263b372b263b372b263b372b263b3727285a0857563b263506286527632653261326032 2 8 (-158703775689132) box12112_29_gram286 box12112_29_gram287
private theorem box12112_29_gram285_checked : box12112_29_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram285_run box12112_29_gram285_left_eq box12112_29_gram285_right_eq box12112_29_gram286_checked box12112_29_gram287_checked

def box12112_29_gram281 : Tree 12 := .split 7 0xa8b57283b863b563865265322130 3 6 (3761456756494) box12112_29_gram282 box12112_29_gram285
private theorem box12112_29_gram281_checked : box12112_29_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram281_run box12112_29_gram281_left_eq box12112_29_gram281_right_eq box12112_29_gram282_checked box12112_29_gram285_checked

private def box12112_29_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram280_right.bind (run row12112Orientation.signs 20 0x51bab1a5a1727132a251512051bab1a5a19472839183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram288_run0 : Option (Grid 12) := box12112_29_gram288_run0Rows.map Grid.ofRows
private theorem box12112_29_gram288_run0_eq : (box12112_29_gram280_right.bind (run row12112Orientation.signs 20 0x51bab1a5a1727132a251512051bab1a5a19472839183b563b37293626532b1328132513292712130)) = box12112_29_gram288_run0 := by decide +kernel

private theorem box12112_29_gram288_run : box12112_29_gram280_right.bind (run row12112Orientation.signs 20 0x51bab1a5a1727132a251512051bab1a5a19472839183b563b37293626532b1328132513292712130) = box12112_29_gram288_run0 :=
  box12112_29_gram288_run0_eq

def box12112_29_gram288 : Tree 12 := .close 20 0x51bab1a5a1727132a251512051bab1a5a19472839183b563b37293626532b1328132513292712130
private theorem box12112_29_gram288_checked : box12112_29_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram280_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram288_run (by decide +kernel)

def box12112_29_gram280 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b37291727285b165b26375327132b3877283b86350828632 2 3 (35376218787846) box12112_29_gram281 box12112_29_gram288
private theorem box12112_29_gram280_checked : box12112_29_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram280_run box12112_29_gram280_left_eq box12112_29_gram280_right_eq box12112_29_gram281_checked box12112_29_gram288_checked

private def box12112_29_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram279_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3728673b173b263763272835082))).map Grid.toRows)
private def box12112_29_gram289_run0 : Option (Grid 12) := box12112_29_gram289_run0Rows.map Grid.ofRows
private theorem box12112_29_gram289_run0_eq : (box12112_29_gram279_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3728673b173b263763272835082)) = box12112_29_gram289_run0 := by decide +kernel

private theorem box12112_29_gram289_run : box12112_29_gram279_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3728673b173b263763272835082) = box12112_29_gram289_run0 :=
  box12112_29_gram289_run0_eq

private def box12112_29_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram289_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram289_left : Option (Grid 12) := box12112_29_gram289_leftRows.map Grid.ofRows
private theorem box12112_29_gram289_left_eq : splitChild? row12112Orientation.signs box12112_29_gram289_run0 0 0 2 3 (35376218787846) false = box12112_29_gram289_left := by decide +kernel

private def box12112_29_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram289_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram289_right : Option (Grid 12) := box12112_29_gram289_rightRows.map Grid.ofRows
private theorem box12112_29_gram289_right_eq : splitChild? row12112Orientation.signs box12112_29_gram289_run0 0 0 2 3 (35376218787846) true = box12112_29_gram289_right := by decide +kernel

private def box12112_29_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram289_left.bind (run row12112Orientation.signs 24 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351635382b372653261322130))).map Grid.toRows)
private def box12112_29_gram290_run0 : Option (Grid 12) := box12112_29_gram290_run0Rows.map Grid.ofRows
private theorem box12112_29_gram290_run0_eq : (box12112_29_gram289_left.bind (run row12112Orientation.signs 24 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351635382b372653261322130)) = box12112_29_gram290_run0 := by decide +kernel

private theorem box12112_29_gram290_run : box12112_29_gram289_left.bind (run row12112Orientation.signs 24 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351635382b372653261322130) = box12112_29_gram290_run0 :=
  box12112_29_gram290_run0_eq

def box12112_29_gram290 : Tree 12 := .close 24 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351635382b372653261322130
private theorem box12112_29_gram290_checked : box12112_29_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram290_run (by decide +kernel)

private def box12112_29_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram289_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051a150a0b8a8b5a1949183b563b263b3729362b8327132b0329271a0b6928672839183b263a653b3729362b0628062506286326532813271325132603292712130))).map Grid.toRows)
private def box12112_29_gram291_run0 : Option (Grid 12) := box12112_29_gram291_run0Rows.map Grid.ofRows
private theorem box12112_29_gram291_run0_eq : (box12112_29_gram289_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051a150a0b8a8b5a1949183b563b263b3729362b8327132b0329271a0b6928672839183b263a653b3729362b0628062506286326532813271325132603292712130)) = box12112_29_gram291_run0 := by decide +kernel

private def box12112_29_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram291_run0.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051))).map Grid.toRows)
private def box12112_29_gram291_run32 : Option (Grid 12) := box12112_29_gram291_run32Rows.map Grid.ofRows
private theorem box12112_29_gram291_run32_eq : (box12112_29_gram291_run0.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051)) = box12112_29_gram291_run32 := by decide +kernel

private theorem box12112_29_gram291_run : box12112_29_gram289_right.bind (run row12112Orientation.signs 53 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051a150a0b8a8b5a1949183b563b263b3729362b8327132b0329271a0b6928672839183b263a653b3729362b0628062506286326532813271325132603292712130) = box12112_29_gram291_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051a150a0b8a8b5a1949183b563b263b3729362b8327132b0329271a0b6928672839183b263a653b3729362b0628062506286326532813271325132603292712130 box12112_29_gram291_run0_eq (box12112_29_gram291_run32_eq)

def box12112_29_gram291 : Tree 12 := .close 53 0xa1b2b1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b132b0329271a051a150a0b8a8b5a1949183b563b263b3729362b8327132b0329271a0b6928672839183b263a653b3729362b0628062506286326532813271325132603292712130
private theorem box12112_29_gram291_checked : box12112_29_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram291_run (by decide +kernel)

def box12112_29_gram289 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3728673b173b263763272835082 2 3 (35376218787846) box12112_29_gram290 box12112_29_gram291
private theorem box12112_29_gram289_checked : box12112_29_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram289_run box12112_29_gram289_left_eq box12112_29_gram289_right_eq box12112_29_gram290_checked box12112_29_gram291_checked

def box12112_29_gram279 : Tree 12 := .split 0 0x0 2 8 (-153078703905424) box12112_29_gram280 box12112_29_gram289
private theorem box12112_29_gram279_checked : box12112_29_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram279_run box12112_29_gram279_left_eq box12112_29_gram279_right_eq box12112_29_gram280_checked box12112_29_gram289_checked

private def box12112_29_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram278_right.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_29_gram292_run0 : Option (Grid 12) := box12112_29_gram292_run0Rows.map Grid.ofRows
private theorem box12112_29_gram292_run0_eq : (box12112_29_gram278_right.bind (run row12112Orientation.signs 1 0xb165)) = box12112_29_gram292_run0 := by decide +kernel

private theorem box12112_29_gram292_run : box12112_29_gram278_right.bind (run row12112Orientation.signs 1 0xb165) = box12112_29_gram292_run0 :=
  box12112_29_gram292_run0_eq

private def box12112_29_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram292_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram292_left : Option (Grid 12) := box12112_29_gram292_leftRows.map Grid.ofRows
private theorem box12112_29_gram292_left_eq : splitChild? row12112Orientation.signs box12112_29_gram292_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram292_left := by decide +kernel

private def box12112_29_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram292_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram292_right : Option (Grid 12) := box12112_29_gram292_rightRows.map Grid.ofRows
private theorem box12112_29_gram292_right_eq : splitChild? row12112Orientation.signs box12112_29_gram292_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram292_right := by decide +kernel

private def box12112_29_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram292_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082))).map Grid.toRows)
private def box12112_29_gram293_run0 : Option (Grid 12) := box12112_29_gram293_run0Rows.map Grid.ofRows
private theorem box12112_29_gram293_run0_eq : (box12112_29_gram292_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082)) = box12112_29_gram293_run0 := by decide +kernel

private theorem box12112_29_gram293_run : box12112_29_gram292_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082) = box12112_29_gram293_run0 :=
  box12112_29_gram293_run0_eq

private def box12112_29_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram293_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram293_left : Option (Grid 12) := box12112_29_gram293_leftRows.map Grid.ofRows
private theorem box12112_29_gram293_left_eq : splitChild? row12112Orientation.signs box12112_29_gram293_run0 0 0 2 3 (35376218787846) false = box12112_29_gram293_left := by decide +kernel

private def box12112_29_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram293_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram293_right : Option (Grid 12) := box12112_29_gram293_rightRows.map Grid.ofRows
private theorem box12112_29_gram293_right_eq : splitChild? row12112Orientation.signs box12112_29_gram293_run0 0 0 2 3 (35376218787846) true = box12112_29_gram293_right := by decide +kernel

private def box12112_29_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram293_left.bind (run row12112Orientation.signs 20 0xb372405154ba7285b563b263b3727532421072857283b2635163b372865275326532613251322130))).map Grid.toRows)
private def box12112_29_gram294_run0 : Option (Grid 12) := box12112_29_gram294_run0Rows.map Grid.ofRows
private theorem box12112_29_gram294_run0_eq : (box12112_29_gram293_left.bind (run row12112Orientation.signs 20 0xb372405154ba7285b563b263b3727532421072857283b2635163b372865275326532613251322130)) = box12112_29_gram294_run0 := by decide +kernel

private theorem box12112_29_gram294_run : box12112_29_gram293_left.bind (run row12112Orientation.signs 20 0xb372405154ba7285b563b263b3727532421072857283b2635163b372865275326532613251322130) = box12112_29_gram294_run0 :=
  box12112_29_gram294_run0_eq

private def box12112_29_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram294_run0 0 0 3 6 (15508197612838) false).map Grid.toRows)
private def box12112_29_gram294_left : Option (Grid 12) := box12112_29_gram294_leftRows.map Grid.ofRows
private theorem box12112_29_gram294_left_eq : splitChild? row12112Orientation.signs box12112_29_gram294_run0 0 0 3 6 (15508197612838) false = box12112_29_gram294_left := by decide +kernel

private def box12112_29_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram294_run0 0 0 3 6 (15508197612838) true).map Grid.toRows)
private def box12112_29_gram294_right : Option (Grid 12) := box12112_29_gram294_rightRows.map Grid.ofRows
private theorem box12112_29_gram294_right_eq : splitChild? row12112Orientation.signs box12112_29_gram294_run0 0 0 3 6 (15508197612838) true = box12112_29_gram294_right := by decide +kernel

private def box12112_29_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram294_left.bind (run row12112Orientation.signs 32 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b1327431643142314310b26343b2b372b4324251405154bab263b43242514310b37291727132405154ba92867285b5637563b2638163516350628632763265326132))).map Grid.toRows)
private def box12112_29_gram295_run0 : Option (Grid 12) := box12112_29_gram295_run0Rows.map Grid.ofRows
private theorem box12112_29_gram295_run0_eq : (box12112_29_gram294_left.bind (run row12112Orientation.signs 32 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b1327431643142314310b26343b2b372b4324251405154bab263b43242514310b37291727132405154ba92867285b5637563b2638163516350628632763265326132)) = box12112_29_gram295_run0 := by decide +kernel

private def box12112_29_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram295_run0.bind (run row12112Orientation.signs 17 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b132))).map Grid.toRows)
private def box12112_29_gram295_run32 : Option (Grid 12) := box12112_29_gram295_run32Rows.map Grid.ofRows
private theorem box12112_29_gram295_run32_eq : (box12112_29_gram295_run0.bind (run row12112Orientation.signs 17 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b132)) = box12112_29_gram295_run32 := by decide +kernel

private theorem box12112_29_gram295_run : box12112_29_gram294_left.bind (run row12112Orientation.signs 49 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b1327431643142314310b26343b2b372b4324251405154bab263b43242514310b37291727132405154ba92867285b5637563b2638163516350628632763265326132) = box12112_29_gram295_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b1327431643142314310b26343b2b372b4324251405154bab263b43242514310b37291727132405154ba92867285b5637563b2638163516350628632763265326132 box12112_29_gram295_run0_eq (box12112_29_gram295_run32_eq)

def box12112_29_gram295 : Tree 12 := .close 49 0x543151baa1b88196a8b5b1a461949174b863b56374b243b2b372a142b4327432b1327431643142314310b26343b2b372b4324251405154bab263b43242514310b37291727132405154ba92867285b5637563b2638163516350628632763265326132
private theorem box12112_29_gram295_checked : box12112_29_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram295_run (by decide +kernel)

private def box12112_29_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram294_right.bind (run row12112Orientation.signs 21 0x51bab1a4a15454bab432b13243104251405154bab563b372b432425154bab563b2635163653261324310))).map Grid.toRows)
private def box12112_29_gram296_run0 : Option (Grid 12) := box12112_29_gram296_run0Rows.map Grid.ofRows
private theorem box12112_29_gram296_run0_eq : (box12112_29_gram294_right.bind (run row12112Orientation.signs 21 0x51bab1a4a15454bab432b13243104251405154bab563b372b432425154bab563b2635163653261324310)) = box12112_29_gram296_run0 := by decide +kernel

private theorem box12112_29_gram296_run : box12112_29_gram294_right.bind (run row12112Orientation.signs 21 0x51bab1a4a15454bab432b13243104251405154bab563b372b432425154bab563b2635163653261324310) = box12112_29_gram296_run0 :=
  box12112_29_gram296_run0_eq

def box12112_29_gram296 : Tree 12 := .close 21 0x51bab1a4a15454bab432b13243104251405154bab563b372b432425154bab563b2635163653261324310
private theorem box12112_29_gram296_checked : box12112_29_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram296_run (by decide +kernel)

def box12112_29_gram294 : Tree 12 := .split 20 0xb372405154ba7285b563b263b3727532421072857283b2635163b372865275326532613251322130 3 6 (15508197612838) box12112_29_gram295 box12112_29_gram296
private theorem box12112_29_gram294_checked : box12112_29_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram293_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram294_run box12112_29_gram294_left_eq box12112_29_gram294_right_eq box12112_29_gram295_checked box12112_29_gram296_checked

private def box12112_29_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram293_right.bind (run row12112Orientation.signs 29 0xa152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130))).map Grid.toRows)
private def box12112_29_gram297_run0 : Option (Grid 12) := box12112_29_gram297_run0Rows.map Grid.ofRows
private theorem box12112_29_gram297_run0_eq : (box12112_29_gram293_right.bind (run row12112Orientation.signs 29 0xa152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130)) = box12112_29_gram297_run0 := by decide +kernel

private theorem box12112_29_gram297_run : box12112_29_gram293_right.bind (run row12112Orientation.signs 29 0xa152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130) = box12112_29_gram297_run0 :=
  box12112_29_gram297_run0_eq

def box12112_29_gram297 : Tree 12 := .close 29 0xa152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130
private theorem box12112_29_gram297_checked : box12112_29_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram297_run (by decide +kernel)

def box12112_29_gram293 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082 2 3 (35376218787846) box12112_29_gram294 box12112_29_gram297
private theorem box12112_29_gram293_checked : box12112_29_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram293_run box12112_29_gram293_left_eq box12112_29_gram293_right_eq box12112_29_gram294_checked box12112_29_gram297_checked

private def box12112_29_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram292_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3728673b263b37276327283b2635082))).map Grid.toRows)
private def box12112_29_gram298_run0 : Option (Grid 12) := box12112_29_gram298_run0Rows.map Grid.ofRows
private theorem box12112_29_gram298_run0_eq : (box12112_29_gram292_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3728673b263b37276327283b2635082)) = box12112_29_gram298_run0 := by decide +kernel

private theorem box12112_29_gram298_run : box12112_29_gram292_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3728673b263b37276327283b2635082) = box12112_29_gram298_run0 :=
  box12112_29_gram298_run0_eq

private def box12112_29_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram298_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram298_left : Option (Grid 12) := box12112_29_gram298_leftRows.map Grid.ofRows
private theorem box12112_29_gram298_left_eq : splitChild? row12112Orientation.signs box12112_29_gram298_run0 0 0 2 3 (35376218787846) false = box12112_29_gram298_left := by decide +kernel

private def box12112_29_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram298_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram298_right : Option (Grid 12) := box12112_29_gram298_rightRows.map Grid.ofRows
private theorem box12112_29_gram298_right_eq : splitChild? row12112Orientation.signs box12112_29_gram298_run0 0 0 2 3 (35376218787846) true = box12112_29_gram298_right := by decide +kernel

private def box12112_29_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram298_left.bind (run row12112Orientation.signs 30 0x51bab1a4a152b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382653261322130))).map Grid.toRows)
private def box12112_29_gram299_run0 : Option (Grid 12) := box12112_29_gram299_run0Rows.map Grid.ofRows
private theorem box12112_29_gram299_run0_eq : (box12112_29_gram298_left.bind (run row12112Orientation.signs 30 0x51bab1a4a152b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382653261322130)) = box12112_29_gram299_run0 := by decide +kernel

private theorem box12112_29_gram299_run : box12112_29_gram298_left.bind (run row12112Orientation.signs 30 0x51bab1a4a152b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382653261322130) = box12112_29_gram299_run0 :=
  box12112_29_gram299_run0_eq

def box12112_29_gram299 : Tree 12 := .close 30 0x51bab1a4a152b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382653261322130
private theorem box12112_29_gram299_checked : box12112_29_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram299_run (by decide +kernel)

private def box12112_29_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram298_right.bind (run row12112Orientation.signs 32 0xb1a551bab1a5a1949183b563b37293629271a150a0b8a0b6a8b572839183b563b063936280625062b832a63286326532b132813271325132b032603292712130))).map Grid.toRows)
private def box12112_29_gram300_run0 : Option (Grid 12) := box12112_29_gram300_run0Rows.map Grid.ofRows
private theorem box12112_29_gram300_run0_eq : (box12112_29_gram298_right.bind (run row12112Orientation.signs 32 0xb1a551bab1a5a1949183b563b37293629271a150a0b8a0b6a8b572839183b563b063936280625062b832a63286326532b132813271325132b032603292712130)) = box12112_29_gram300_run0 := by decide +kernel

private theorem box12112_29_gram300_run : box12112_29_gram298_right.bind (run row12112Orientation.signs 32 0xb1a551bab1a5a1949183b563b37293629271a150a0b8a0b6a8b572839183b563b063936280625062b832a63286326532b132813271325132b032603292712130) = box12112_29_gram300_run0 :=
  box12112_29_gram300_run0_eq

def box12112_29_gram300 : Tree 12 := .close 32 0xb1a551bab1a5a1949183b563b37293629271a150a0b8a0b6a8b572839183b563b063936280625062b832a63286326532b132813271325132b032603292712130
private theorem box12112_29_gram300_checked : box12112_29_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram300_run (by decide +kernel)

def box12112_29_gram298 : Tree 12 := .split 14 0xb372b263b372b263b372b263b3728673b263b37276327283b2635082 2 3 (35376218787846) box12112_29_gram299 box12112_29_gram300
private theorem box12112_29_gram298_checked : box12112_29_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram298_run box12112_29_gram298_left_eq box12112_29_gram298_right_eq box12112_29_gram299_checked box12112_29_gram300_checked

def box12112_29_gram292 : Tree 12 := .split 1 0xb165 2 8 (-153078703905424) box12112_29_gram293 box12112_29_gram298
private theorem box12112_29_gram292_checked : box12112_29_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram292_run box12112_29_gram292_left_eq box12112_29_gram292_right_eq box12112_29_gram293_checked box12112_29_gram298_checked

def box12112_29_gram278 : Tree 12 := .split 8 0x72857532728575637632728365322130 3 6 (9634827184666) box12112_29_gram279 box12112_29_gram292
private theorem box12112_29_gram278_checked : box12112_29_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram278_run box12112_29_gram278_left_eq box12112_29_gram278_right_eq box12112_29_gram279_checked box12112_29_gram292_checked

private def box12112_29_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram277_right.bind (run row12112Orientation.signs 13 0x9271728575327285752172837263b16286328132613251322130))).map Grid.toRows)
private def box12112_29_gram301_run0 : Option (Grid 12) := box12112_29_gram301_run0Rows.map Grid.ofRows
private theorem box12112_29_gram301_run0_eq : (box12112_29_gram277_right.bind (run row12112Orientation.signs 13 0x9271728575327285752172837263b16286328132613251322130)) = box12112_29_gram301_run0 := by decide +kernel

private theorem box12112_29_gram301_run : box12112_29_gram277_right.bind (run row12112Orientation.signs 13 0x9271728575327285752172837263b16286328132613251322130) = box12112_29_gram301_run0 :=
  box12112_29_gram301_run0_eq

private def box12112_29_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram301_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram301_left : Option (Grid 12) := box12112_29_gram301_leftRows.map Grid.ofRows
private theorem box12112_29_gram301_left_eq : splitChild? row12112Orientation.signs box12112_29_gram301_run0 0 0 3 6 (9634827184666) false = box12112_29_gram301_left := by decide +kernel

private def box12112_29_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram301_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram301_right : Option (Grid 12) := box12112_29_gram301_rightRows.map Grid.ofRows
private theorem box12112_29_gram301_right_eq : splitChild? row12112Orientation.signs box12112_29_gram301_run0 0 0 3 6 (9634827184666) true = box12112_29_gram301_right := by decide +kernel

private def box12112_29_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram301_left.bind (run row12112Orientation.signs 6 0x867393629062863276326132))).map Grid.toRows)
private def box12112_29_gram302_run0 : Option (Grid 12) := box12112_29_gram302_run0Rows.map Grid.ofRows
private theorem box12112_29_gram302_run0_eq : (box12112_29_gram301_left.bind (run row12112Orientation.signs 6 0x867393629062863276326132)) = box12112_29_gram302_run0 := by decide +kernel

private theorem box12112_29_gram302_run : box12112_29_gram301_left.bind (run row12112Orientation.signs 6 0x867393629062863276326132) = box12112_29_gram302_run0 :=
  box12112_29_gram302_run0_eq

private def box12112_29_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram302_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram302_left : Option (Grid 12) := box12112_29_gram302_leftRows.map Grid.ofRows
private theorem box12112_29_gram302_left_eq : splitChild? row12112Orientation.signs box12112_29_gram302_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram302_left := by decide +kernel

private def box12112_29_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram302_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram302_right : Option (Grid 12) := box12112_29_gram302_rightRows.map Grid.ofRows
private theorem box12112_29_gram302_right_eq : splitChild? row12112Orientation.signs box12112_29_gram302_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram302_right := by decide +kernel

private def box12112_29_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram302_left.bind (run row12112Orientation.signs 16 0x8096603286919081907132618031702161988196728391837183815286328132))).map Grid.toRows)
private def box12112_29_gram303_run0 : Option (Grid 12) := box12112_29_gram303_run0Rows.map Grid.ofRows
private theorem box12112_29_gram303_run0_eq : (box12112_29_gram302_left.bind (run row12112Orientation.signs 16 0x8096603286919081907132618031702161988196728391837183815286328132)) = box12112_29_gram303_run0 := by decide +kernel

private theorem box12112_29_gram303_run : box12112_29_gram302_left.bind (run row12112Orientation.signs 16 0x8096603286919081907132618031702161988196728391837183815286328132) = box12112_29_gram303_run0 :=
  box12112_29_gram303_run0_eq

def box12112_29_gram303 : Tree 12 := .close 16 0x8096603286919081907132618031702161988196728391837183815286328132
private theorem box12112_29_gram303_checked : box12112_29_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram303_run (by decide +kernel)

private def box12112_29_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram302_right.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863))).map Grid.toRows)
private def box12112_29_gram304_run0 : Option (Grid 12) := box12112_29_gram304_run0Rows.map Grid.ofRows
private theorem box12112_29_gram304_run0_eq : (box12112_29_gram302_right.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863)) = box12112_29_gram304_run0 := by decide +kernel

private theorem box12112_29_gram304_run : box12112_29_gram302_right.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863) = box12112_29_gram304_run0 :=
  box12112_29_gram304_run0_eq

private def box12112_29_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram304_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram304_left : Option (Grid 12) := box12112_29_gram304_leftRows.map Grid.ofRows
private theorem box12112_29_gram304_left_eq : splitChild? row12112Orientation.signs box12112_29_gram304_run0 0 0 2 3 (47474407035858) false = box12112_29_gram304_left := by decide +kernel

private def box12112_29_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram304_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram304_right : Option (Grid 12) := box12112_29_gram304_rightRows.map Grid.ofRows
private theorem box12112_29_gram304_right_eq : splitChild? row12112Orientation.signs box12112_29_gram304_run0 0 0 2 3 (47474407035858) true = box12112_29_gram304_right := by decide +kernel

private def box12112_29_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram304_left.bind (run row12112Orientation.signs 24 0xb1a5b563b372a1526532b132a2b1a251b321532151bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram305_run0 : Option (Grid 12) := box12112_29_gram305_run0Rows.map Grid.ofRows
private theorem box12112_29_gram305_run0_eq : (box12112_29_gram304_left.bind (run row12112Orientation.signs 24 0xb1a5b563b372a1526532b132a2b1a251b321532151bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_29_gram305_run0 := by decide +kernel

private theorem box12112_29_gram305_run : box12112_29_gram304_left.bind (run row12112Orientation.signs 24 0xb1a5b563b372a1526532b132a2b1a251b321532151bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_29_gram305_run0 :=
  box12112_29_gram305_run0_eq

def box12112_29_gram305 : Tree 12 := .close 24 0xb1a5b563b372a1526532b132a2b1a251b321532151bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_29_gram305_checked : box12112_29_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram305_run (by decide +kernel)

private def box12112_29_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b873b5635182b372a1727281a2518631b3218196b1a5a19472839183b563b263815286326532b13281327132613251322130))).map Grid.toRows)
private def box12112_29_gram306_run0 : Option (Grid 12) := box12112_29_gram306_run0Rows.map Grid.ofRows
private theorem box12112_29_gram306_run0_eq : (box12112_29_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b873b5635182b372a1727281a2518631b3218196b1a5a19472839183b563b263815286326532b13281327132613251322130)) = box12112_29_gram306_run0 := by decide +kernel

private theorem box12112_29_gram306_run : box12112_29_gram304_right.bind (run row12112Orientation.signs 30 0x51baa1b88196a8b5b1a5b873b5635182b372a1727281a2518631b3218196b1a5a19472839183b563b263815286326532b13281327132613251322130) = box12112_29_gram306_run0 :=
  box12112_29_gram306_run0_eq

def box12112_29_gram306 : Tree 12 := .close 30 0x51baa1b88196a8b5b1a5b873b5635182b372a1727281a2518631b3218196b1a5a19472839183b563b263815286326532b13281327132613251322130
private theorem box12112_29_gram306_checked : box12112_29_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram306_run (by decide +kernel)

def box12112_29_gram304 : Tree 12 := .split 21 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863 2 3 (47474407035858) box12112_29_gram305 box12112_29_gram306
private theorem box12112_29_gram304_checked : box12112_29_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram304_run box12112_29_gram304_left_eq box12112_29_gram304_right_eq box12112_29_gram305_checked box12112_29_gram306_checked

def box12112_29_gram302 : Tree 12 := .split 6 0x867393629062863276326132 2 8 (-153078703905424) box12112_29_gram303 box12112_29_gram304
private theorem box12112_29_gram302_checked : box12112_29_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram302_run box12112_29_gram302_left_eq box12112_29_gram302_right_eq box12112_29_gram303_checked box12112_29_gram304_checked

private def box12112_29_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram301_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2639271b38791838673b86350639362763265326032))).map Grid.toRows)
private def box12112_29_gram307_run0 : Option (Grid 12) := box12112_29_gram307_run0Rows.map Grid.ofRows
private theorem box12112_29_gram307_run0_eq : (box12112_29_gram301_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2639271b38791838673b86350639362763265326032)) = box12112_29_gram307_run0 := by decide +kernel

private theorem box12112_29_gram307_run : box12112_29_gram301_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2639271b38791838673b86350639362763265326032) = box12112_29_gram307_run0 :=
  box12112_29_gram307_run0_eq

private def box12112_29_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram307_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram307_left : Option (Grid 12) := box12112_29_gram307_leftRows.map Grid.ofRows
private theorem box12112_29_gram307_left_eq : splitChild? row12112Orientation.signs box12112_29_gram307_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram307_left := by decide +kernel

private def box12112_29_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram307_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram307_right : Option (Grid 12) := box12112_29_gram307_rightRows.map Grid.ofRows
private theorem box12112_29_gram307_right_eq : splitChild? row12112Orientation.signs box12112_29_gram307_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram307_right := by decide +kernel

private def box12112_29_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram307_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298a8b572859183b563b263b0637582b872b3729362a0528052653250329271a051512092867285a1947583728391837183b863b26353825082b372815286328132))).map Grid.toRows)
private def box12112_29_gram308_run0 : Option (Grid 12) := box12112_29_gram308_run0Rows.map Grid.ofRows
private theorem box12112_29_gram308_run0_eq : (box12112_29_gram307_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298a8b572859183b563b263b0637582b872b3729362a0528052653250329271a051512092867285a1947583728391837183b863b26353825082b372815286328132)) = box12112_29_gram308_run0 := by decide +kernel

private def box12112_29_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram308_run0.bind (run row12112Orientation.signs 16 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298))).map Grid.toRows)
private def box12112_29_gram308_run32 : Option (Grid 12) := box12112_29_gram308_run32Rows.map Grid.ofRows
private theorem box12112_29_gram308_run32_eq : (box12112_29_gram308_run0.bind (run row12112Orientation.signs 16 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298)) = box12112_29_gram308_run32 := by decide +kernel

private theorem box12112_29_gram308_run : box12112_29_gram307_left.bind (run row12112Orientation.signs 48 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298a8b572859183b563b263b0637582b872b3729362a0528052653250329271a051512092867285a1947583728391837183b863b26353825082b372815286328132) = box12112_29_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298a8b572859183b563b263b0637582b872b3729362a0528052653250329271a051512092867285a1947583728391837183b863b26353825082b372815286328132 box12112_29_gram308_run0_eq (box12112_29_gram308_run32_eq)

def box12112_29_gram308 : Tree 12 := .close 48 0xb1a5a194b5635382b372b172a172653271325132a251a941a1502130a0b83298a8b572859183b563b263b0637582b872b3729362a0528052653250329271a051512092867285a1947583728391837183b863b26353825082b372815286328132
private theorem box12112_29_gram308_checked : box12112_29_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram308_run (by decide +kernel)

private def box12112_29_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram307_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b372b263b37272855082))).map Grid.toRows)
private def box12112_29_gram309_run0 : Option (Grid 12) := box12112_29_gram309_run0Rows.map Grid.ofRows
private theorem box12112_29_gram309_run0_eq : (box12112_29_gram307_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b372b263b37272855082)) = box12112_29_gram309_run0 := by decide +kernel

private theorem box12112_29_gram309_run : box12112_29_gram307_right.bind (run row12112Orientation.signs 9 0xb263b372b263b063b372b263b37272855082) = box12112_29_gram309_run0 :=
  box12112_29_gram309_run0_eq

private def box12112_29_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram309_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram309_left : Option (Grid 12) := box12112_29_gram309_leftRows.map Grid.ofRows
private theorem box12112_29_gram309_left_eq : splitChild? row12112Orientation.signs box12112_29_gram309_run0 0 0 2 3 (47474407035858) false = box12112_29_gram309_left := by decide +kernel

private def box12112_29_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram309_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram309_right : Option (Grid 12) := box12112_29_gram309_rightRows.map Grid.ofRows
private theorem box12112_29_gram309_right_eq : splitChild? row12112Orientation.signs box12112_29_gram309_run0 0 0 2 3 (47474407035858) true = box12112_29_gram309_right := by decide +kernel

private def box12112_29_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram309_left.bind (run row12112Orientation.signs 26 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a05280526532b13281325132b03250322130))).map Grid.toRows)
private def box12112_29_gram310_run0 : Option (Grid 12) := box12112_29_gram310_run0Rows.map Grid.ofRows
private theorem box12112_29_gram310_run0_eq : (box12112_29_gram309_left.bind (run row12112Orientation.signs 26 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a05280526532b13281325132b03250322130)) = box12112_29_gram310_run0 := by decide +kernel

private theorem box12112_29_gram310_run : box12112_29_gram309_left.bind (run row12112Orientation.signs 26 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a05280526532b13281325132b03250322130) = box12112_29_gram310_run0 :=
  box12112_29_gram310_run0_eq

def box12112_29_gram310 : Tree 12 := .close 26 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b863b563b263b3729362a05280526532b13281325132b03250322130
private theorem box12112_29_gram310_checked : box12112_29_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram310_run (by decide +kernel)

private def box12112_29_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram309_right.bind (run row12112Orientation.signs 22 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b832b13281325132b03250322130))).map Grid.toRows)
private def box12112_29_gram311_run0 : Option (Grid 12) := box12112_29_gram311_run0Rows.map Grid.ofRows
private theorem box12112_29_gram311_run0_eq : (box12112_29_gram309_right.bind (run row12112Orientation.signs 22 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b832b13281325132b03250322130)) = box12112_29_gram311_run0 := by decide +kernel

private theorem box12112_29_gram311_run : box12112_29_gram309_right.bind (run row12112Orientation.signs 22 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b832b13281325132b03250322130) = box12112_29_gram311_run0 :=
  box12112_29_gram311_run0_eq

def box12112_29_gram311 : Tree 12 := .close 22 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563a0528052b832b13281325132b03250322130
private theorem box12112_29_gram311_checked : box12112_29_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram311_run (by decide +kernel)

def box12112_29_gram309 : Tree 12 := .split 9 0xb263b372b263b063b372b263b37272855082 2 3 (47474407035858) box12112_29_gram310 box12112_29_gram311
private theorem box12112_29_gram309_checked : box12112_29_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram309_run box12112_29_gram309_left_eq box12112_29_gram309_right_eq box12112_29_gram310_checked box12112_29_gram311_checked

def box12112_29_gram307 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b2639271b38791838673b86350639362763265326032 2 8 (-153078703905424) box12112_29_gram308 box12112_29_gram309
private theorem box12112_29_gram307_checked : box12112_29_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram307_run box12112_29_gram307_left_eq box12112_29_gram307_right_eq box12112_29_gram308_checked box12112_29_gram309_checked

def box12112_29_gram301 : Tree 12 := .split 13 0x9271728575327285752172837263b16286328132613251322130 3 6 (9634827184666) box12112_29_gram302 box12112_29_gram307
private theorem box12112_29_gram301_checked : box12112_29_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram301_run box12112_29_gram301_left_eq box12112_29_gram301_right_eq box12112_29_gram302_checked box12112_29_gram307_checked

def box12112_29_gram277 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram278 box12112_29_gram301
theorem box12112_29_gram277_checked : box12112_29_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram277_run box12112_29_gram277_left_eq box12112_29_gram277_right_eq box12112_29_gram278_checked box12112_29_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

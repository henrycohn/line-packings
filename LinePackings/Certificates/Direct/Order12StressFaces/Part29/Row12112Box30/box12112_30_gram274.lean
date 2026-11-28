module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram273_left.bind (run row12112Orientation.signs 9 0x728575327285753272857563763272836532))).map Grid.toRows)
private def box12112_30_gram274_run0 : Option (Grid 12) := box12112_30_gram274_run0Rows.map Grid.ofRows
private theorem box12112_30_gram274_run0_eq : (box12112_30_gram273_left.bind (run row12112Orientation.signs 9 0x728575327285753272857563763272836532)) = box12112_30_gram274_run0 := by decide +kernel

private theorem box12112_30_gram274_run : box12112_30_gram273_left.bind (run row12112Orientation.signs 9 0x728575327285753272857563763272836532) = box12112_30_gram274_run0 :=
  box12112_30_gram274_run0_eq

private def box12112_30_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram274_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram274_left : Option (Grid 12) := box12112_30_gram274_leftRows.map Grid.ofRows
private theorem box12112_30_gram274_left_eq : splitChild? row12112Orientation.signs box12112_30_gram274_run0 0 0 3 6 (10076956707081) false = box12112_30_gram274_left := by decide +kernel

private def box12112_30_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram274_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram274_right : Option (Grid 12) := box12112_30_gram274_rightRows.map Grid.ofRows
private theorem box12112_30_gram274_right_eq : splitChild? row12112Orientation.signs box12112_30_gram274_run0 0 0 3 6 (10076956707081) true = box12112_30_gram274_right := by decide +kernel

private theorem box12112_30_gram275_run : box12112_30_gram274_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram274_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram274_left

private def box12112_30_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram274_left 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram275_left : Option (Grid 12) := box12112_30_gram275_leftRows.map Grid.ofRows
private theorem box12112_30_gram275_left_eq : splitChild? row12112Orientation.signs box12112_30_gram274_left 0 0 2 8 (-153377337276482) false = box12112_30_gram275_left := by decide +kernel

private def box12112_30_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram274_left 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram275_right : Option (Grid 12) := box12112_30_gram275_rightRows.map Grid.ofRows
private theorem box12112_30_gram275_right_eq : splitChild? row12112Orientation.signs box12112_30_gram274_left 0 0 2 8 (-153377337276482) true = box12112_30_gram275_right := by decide +kernel

private def box12112_30_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram275_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b372b165b263b372917271327285b2637532b3877283b86350828632))).map Grid.toRows)
private def box12112_30_gram276_run0 : Option (Grid 12) := box12112_30_gram276_run0Rows.map Grid.ofRows
private theorem box12112_30_gram276_run0_eq : (box12112_30_gram275_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b372b165b263b372917271327285b2637532b3877283b86350828632)) = box12112_30_gram276_run0 := by decide +kernel

private theorem box12112_30_gram276_run : box12112_30_gram275_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b372b165b263b372917271327285b2637532b3877283b86350828632) = box12112_30_gram276_run0 :=
  box12112_30_gram276_run0_eq

private def box12112_30_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram276_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram276_left : Option (Grid 12) := box12112_30_gram276_leftRows.map Grid.ofRows
private theorem box12112_30_gram276_left_eq : splitChild? row12112Orientation.signs box12112_30_gram276_run0 0 0 2 3 (35853926302227) false = box12112_30_gram276_left := by decide +kernel

private def box12112_30_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram276_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram276_right : Option (Grid 12) := box12112_30_gram276_rightRows.map Grid.ofRows
private theorem box12112_30_gram276_right_eq : splitChild? row12112Orientation.signs box12112_30_gram276_run0 0 0 2 3 (35853926302227) true = box12112_30_gram276_right := by decide +kernel

private def box12112_30_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram276_left.bind (run row12112Orientation.signs 6 0x4210a8b5b863b56365322130))).map Grid.toRows)
private def box12112_30_gram277_run0 : Option (Grid 12) := box12112_30_gram277_run0Rows.map Grid.ofRows
private theorem box12112_30_gram277_run0_eq : (box12112_30_gram276_left.bind (run row12112Orientation.signs 6 0x4210a8b5b863b56365322130)) = box12112_30_gram277_run0 := by decide +kernel

private theorem box12112_30_gram277_run : box12112_30_gram276_left.bind (run row12112Orientation.signs 6 0x4210a8b5b863b56365322130) = box12112_30_gram277_run0 :=
  box12112_30_gram277_run0_eq

private def box12112_30_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram277_run0 0 0 3 6 (4211157207408) false).map Grid.toRows)
private def box12112_30_gram277_left : Option (Grid 12) := box12112_30_gram277_leftRows.map Grid.ofRows
private theorem box12112_30_gram277_left_eq : splitChild? row12112Orientation.signs box12112_30_gram277_run0 0 0 3 6 (4211157207408) false = box12112_30_gram277_left := by decide +kernel

private def box12112_30_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram277_run0 0 0 3 6 (4211157207408) true).map Grid.toRows)
private def box12112_30_gram277_right : Option (Grid 12) := box12112_30_gram277_rightRows.map Grid.ofRows
private theorem box12112_30_gram277_right_eq : splitChild? row12112Orientation.signs box12112_30_gram277_run0 0 0 3 6 (4211157207408) true = box12112_30_gram277_right := by decide +kernel

private def box12112_30_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram277_left.bind (run row12112Orientation.signs 15 0xb263b372b132b032b263b3727285a0857563b26350628632763261326032))).map Grid.toRows)
private def box12112_30_gram278_run0 : Option (Grid 12) := box12112_30_gram278_run0Rows.map Grid.ofRows
private theorem box12112_30_gram278_run0_eq : (box12112_30_gram277_left.bind (run row12112Orientation.signs 15 0xb263b372b132b032b263b3727285a0857563b26350628632763261326032)) = box12112_30_gram278_run0 := by decide +kernel

private theorem box12112_30_gram278_run : box12112_30_gram277_left.bind (run row12112Orientation.signs 15 0xb263b372b132b032b263b3727285a0857563b26350628632763261326032) = box12112_30_gram278_run0 :=
  box12112_30_gram278_run0_eq

private def box12112_30_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram278_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram278_left : Option (Grid 12) := box12112_30_gram278_leftRows.map Grid.ofRows
private theorem box12112_30_gram278_left_eq : splitChild? row12112Orientation.signs box12112_30_gram278_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram278_left := by decide +kernel

private def box12112_30_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram278_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram278_right : Option (Grid 12) := box12112_30_gram278_rightRows.map Grid.ofRows
private theorem box12112_30_gram278_right_eq : splitChild? row12112Orientation.signs box12112_30_gram278_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram278_right := by decide +kernel

private def box12112_30_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram278_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b37291727132928672838163538286528632))).map Grid.toRows)
private def box12112_30_gram279_run0 : Option (Grid 12) := box12112_30_gram279_run0Rows.map Grid.ofRows
private theorem box12112_30_gram279_run0_eq : (box12112_30_gram278_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b37291727132928672838163538286528632)) = box12112_30_gram279_run0 := by decide +kernel

private theorem box12112_30_gram279_run : box12112_30_gram278_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b5635163b872b37291727132928672838163538286528632) = box12112_30_gram279_run0 :=
  box12112_30_gram279_run0_eq

def box12112_30_gram279 : Tree 12 := .close 17 0x51baa1b8a8b5b1a5a194b5635163b872b37291727132928672838163538286528632
private theorem box12112_30_gram279_checked : box12112_30_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram279_run (by decide +kernel)

private def box12112_30_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram278_right.bind (run row12112Orientation.signs 32 0x805151baa1b8a8b5b1a5b563b872b372b132a150a0b8a8b5a194b563b263b063b872b3729172a051a150a0b89286a8b5a194b563b26381635163b063b872b3729172806286326532713292867283538250828652))).map Grid.toRows)
private def box12112_30_gram280_run0 : Option (Grid 12) := box12112_30_gram280_run0Rows.map Grid.ofRows
private theorem box12112_30_gram280_run0_eq : (box12112_30_gram278_right.bind (run row12112Orientation.signs 32 0x805151baa1b8a8b5b1a5b563b872b372b132a150a0b8a8b5a194b563b263b063b872b3729172a051a150a0b89286a8b5a194b563b26381635163b063b872b3729172806286326532713292867283538250828652)) = box12112_30_gram280_run0 := by decide +kernel

private def box12112_30_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram280_run0.bind (run row12112Orientation.signs 10 0x805151baa1b8a8b5b1a5b563b872b372b132a150))).map Grid.toRows)
private def box12112_30_gram280_run32 : Option (Grid 12) := box12112_30_gram280_run32Rows.map Grid.ofRows
private theorem box12112_30_gram280_run32_eq : (box12112_30_gram280_run0.bind (run row12112Orientation.signs 10 0x805151baa1b8a8b5b1a5b563b872b372b132a150)) = box12112_30_gram280_run32 := by decide +kernel

private theorem box12112_30_gram280_run : box12112_30_gram278_right.bind (run row12112Orientation.signs 42 0x805151baa1b8a8b5b1a5b563b872b372b132a150a0b8a8b5a194b563b263b063b872b3729172a051a150a0b89286a8b5a194b563b26381635163b063b872b3729172806286326532713292867283538250828652) = box12112_30_gram280_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x805151baa1b8a8b5b1a5b563b872b372b132a150a0b8a8b5a194b563b263b063b872b3729172a051a150a0b89286a8b5a194b563b26381635163b063b872b3729172806286326532713292867283538250828652 box12112_30_gram280_run0_eq (box12112_30_gram280_run32_eq)

def box12112_30_gram280 : Tree 12 := .close 42 0x805151baa1b8a8b5b1a5b563b872b372b132a150a0b8a8b5a194b563b263b063b872b3729172a051a150a0b89286a8b5a194b563b26381635163b063b872b3729172806286326532713292867283538250828652
private theorem box12112_30_gram280_checked : box12112_30_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram280_run (by decide +kernel)

def box12112_30_gram278 : Tree 12 := .split 15 0xb263b372b132b032b263b3727285a0857563b26350628632763261326032 2 8 (-158991017518431) box12112_30_gram279 box12112_30_gram280
private theorem box12112_30_gram278_checked : box12112_30_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram278_run box12112_30_gram278_left_eq box12112_30_gram278_right_eq box12112_30_gram279_checked box12112_30_gram280_checked

private def box12112_30_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram277_right.bind (run row12112Orientation.signs 5 0xb263b372b26365326132))).map Grid.toRows)
private def box12112_30_gram281_run0 : Option (Grid 12) := box12112_30_gram281_run0Rows.map Grid.ofRows
private theorem box12112_30_gram281_run0_eq : (box12112_30_gram277_right.bind (run row12112Orientation.signs 5 0xb263b372b26365326132)) = box12112_30_gram281_run0 := by decide +kernel

private theorem box12112_30_gram281_run : box12112_30_gram277_right.bind (run row12112Orientation.signs 5 0xb263b372b26365326132) = box12112_30_gram281_run0 :=
  box12112_30_gram281_run0_eq

private def box12112_30_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram281_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram281_left : Option (Grid 12) := box12112_30_gram281_leftRows.map Grid.ofRows
private theorem box12112_30_gram281_left_eq : splitChild? row12112Orientation.signs box12112_30_gram281_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram281_left := by decide +kernel

private def box12112_30_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram281_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram281_right : Option (Grid 12) := box12112_30_gram281_rightRows.map Grid.ofRows
private theorem box12112_30_gram281_right_eq : splitChild? row12112Orientation.signs box12112_30_gram281_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram281_right := by decide +kernel

private def box12112_30_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram281_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532713292867285758372838163538286528632b132))).map Grid.toRows)
private def box12112_30_gram282_run0 : Option (Grid 12) := box12112_30_gram282_run0Rows.map Grid.ofRows
private theorem box12112_30_gram282_run0_eq : (box12112_30_gram281_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532713292867285758372838163538286528632b132)) = box12112_30_gram282_run0 := by decide +kernel

private theorem box12112_30_gram282_run : box12112_30_gram281_left.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532713292867285758372838163538286528632b132) = box12112_30_gram282_run0 :=
  box12112_30_gram282_run0_eq

def box12112_30_gram282 : Tree 12 := .close 21 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532713292867285758372838163538286528632b132
private theorem box12112_30_gram282_checked : box12112_30_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram282_run (by decide +kernel)

private def box12112_30_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram281_right.bind (run row12112Orientation.signs 32 0x6194917474b2b432743264327431423143104296b26343b2b37264514251405154ba9172b4324251431054ba9286b563b2635163b372863265327132405154ba7283b5635163538250828652))).map Grid.toRows)
private def box12112_30_gram283_run0 : Option (Grid 12) := box12112_30_gram283_run0Rows.map Grid.ofRows
private theorem box12112_30_gram283_run0_eq : (box12112_30_gram281_right.bind (run row12112Orientation.signs 32 0x6194917474b2b432743264327431423143104296b26343b2b37264514251405154ba9172b4324251431054ba9286b563b2635163b372863265327132405154ba7283b5635163538250828652)) = box12112_30_gram283_run0 := by decide +kernel

private def box12112_30_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram283_run0.bind (run row12112Orientation.signs 6 0x6194917474b2b43274326432))).map Grid.toRows)
private def box12112_30_gram283_run32 : Option (Grid 12) := box12112_30_gram283_run32Rows.map Grid.ofRows
private theorem box12112_30_gram283_run32_eq : (box12112_30_gram283_run0.bind (run row12112Orientation.signs 6 0x6194917474b2b43274326432)) = box12112_30_gram283_run32 := by decide +kernel

private theorem box12112_30_gram283_run : box12112_30_gram281_right.bind (run row12112Orientation.signs 38 0x6194917474b2b432743264327431423143104296b26343b2b37264514251405154ba9172b4324251431054ba9286b563b2635163b372863265327132405154ba7283b5635163538250828652) = box12112_30_gram283_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x6194917474b2b432743264327431423143104296b26343b2b37264514251405154ba9172b4324251431054ba9286b563b2635163b372863265327132405154ba7283b5635163538250828652 box12112_30_gram283_run0_eq (box12112_30_gram283_run32_eq)

def box12112_30_gram283 : Tree 12 := .close 38 0x6194917474b2b432743264327431423143104296b26343b2b37264514251405154ba9172b4324251431054ba9286b563b2635163b372863265327132405154ba7283b5635163538250828652
private theorem box12112_30_gram283_checked : box12112_30_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram283_run (by decide +kernel)

def box12112_30_gram281 : Tree 12 := .split 5 0xb263b372b26365326132 2 8 (-158991017518431) box12112_30_gram282 box12112_30_gram283
private theorem box12112_30_gram281_checked : box12112_30_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram281_run box12112_30_gram281_left_eq box12112_30_gram281_right_eq box12112_30_gram282_checked box12112_30_gram283_checked

def box12112_30_gram277 : Tree 12 := .split 6 0x4210a8b5b863b56365322130 3 6 (4211157207408) box12112_30_gram278 box12112_30_gram281
private theorem box12112_30_gram277_checked : box12112_30_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram277_run box12112_30_gram277_left_eq box12112_30_gram277_right_eq box12112_30_gram278_checked box12112_30_gram281_checked

private def box12112_30_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram276_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1726532a251512051bab1a57285a194758372839183b5635163538293626532b132813271326132513292712130))).map Grid.toRows)
private def box12112_30_gram284_run0 : Option (Grid 12) := box12112_30_gram284_run0Rows.map Grid.ofRows
private theorem box12112_30_gram284_run0_eq : (box12112_30_gram276_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1726532a251512051bab1a57285a194758372839183b5635163538293626532b132813271326132513292712130)) = box12112_30_gram284_run0 := by decide +kernel

private theorem box12112_30_gram284_run : box12112_30_gram276_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1726532a251512051bab1a57285a194758372839183b5635163538293626532b132813271326132513292712130) = box12112_30_gram284_run0 :=
  box12112_30_gram284_run0_eq

def box12112_30_gram284 : Tree 12 := .close 27 0x51bab1a5b563b372a1726532a251512051bab1a57285a194758372839183b5635163538293626532b132813271326132513292712130
private theorem box12112_30_gram284_checked : box12112_30_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram276_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram284_run (by decide +kernel)

def box12112_30_gram276 : Tree 12 := .split 22 0xb372b263b372b263b372b263b372b263b372b165b263b372917271327285b2637532b3877283b86350828632 2 3 (35853926302227) box12112_30_gram277 box12112_30_gram284
private theorem box12112_30_gram276_checked : box12112_30_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram275_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram276_run box12112_30_gram276_left_eq box12112_30_gram276_right_eq box12112_30_gram277_checked box12112_30_gram284_checked

private def box12112_30_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram275_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b165b26372838652))).map Grid.toRows)
private def box12112_30_gram285_run0 : Option (Grid 12) := box12112_30_gram285_run0Rows.map Grid.ofRows
private theorem box12112_30_gram285_run0_eq : (box12112_30_gram275_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b165b26372838652)) = box12112_30_gram285_run0 := by decide +kernel

private theorem box12112_30_gram285_run : box12112_30_gram275_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b165b26372838652) = box12112_30_gram285_run0 :=
  box12112_30_gram285_run0_eq

private def box12112_30_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram285_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram285_left : Option (Grid 12) := box12112_30_gram285_leftRows.map Grid.ofRows
private theorem box12112_30_gram285_left_eq : splitChild? row12112Orientation.signs box12112_30_gram285_run0 0 0 2 3 (35853926302227) false = box12112_30_gram285_left := by decide +kernel

private def box12112_30_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram285_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram285_right : Option (Grid 12) := box12112_30_gram285_rightRows.map Grid.ofRows
private theorem box12112_30_gram285_right_eq : splitChild? row12112Orientation.signs box12112_30_gram285_run0 0 0 2 3 (35853926302227) true = box12112_30_gram285_right := by decide +kernel

private def box12112_30_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram285_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b4324251431054bab563b372b4324251405154bab563b2635163b3726532b132813242107283b26381635382b3728632613250322130))).map Grid.toRows)
private def box12112_30_gram286_run0 : Option (Grid 12) := box12112_30_gram286_run0Rows.map Grid.ofRows
private theorem box12112_30_gram286_run0_eq : (box12112_30_gram285_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b4324251431054bab563b372b4324251405154bab563b2635163b3726532b132813242107283b26381635382b3728632613250322130)) = box12112_30_gram286_run0 := by decide +kernel

private def box12112_30_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram286_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_30_gram286_run32 : Option (Grid 12) := box12112_30_gram286_run32Rows.map Grid.ofRows
private theorem box12112_30_gram286_run32_eq : (box12112_30_gram286_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_30_gram286_run32 := by decide +kernel

private theorem box12112_30_gram286_run : box12112_30_gram285_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a4a154b832b4324251431054bab563b372b4324251405154bab563b2635163b3726532b132813242107283b26381635382b3728632613250322130) = box12112_30_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a4a154b832b4324251431054bab563b372b4324251405154bab563b2635163b3726532b132813242107283b26381635382b3728632613250322130 box12112_30_gram286_run0_eq (box12112_30_gram286_run32_eq)

def box12112_30_gram286 : Tree 12 := .close 33 0x51baa1b8a8b5b1a4a154b832b4324251431054bab563b372b4324251405154bab563b2635163b3726532b132813242107283b26381635382b3728632613250322130
private theorem box12112_30_gram286_checked : box12112_30_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram286_run (by decide +kernel)

private def box12112_30_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram285_right.bind (run row12112Orientation.signs 25 0xb132b372b263b372b263b37292719183b263b37293629271713272839183b263b37293628652863265328132513292712130))).map Grid.toRows)
private def box12112_30_gram287_run0 : Option (Grid 12) := box12112_30_gram287_run0Rows.map Grid.ofRows
private theorem box12112_30_gram287_run0_eq : (box12112_30_gram285_right.bind (run row12112Orientation.signs 25 0xb132b372b263b372b263b37292719183b263b37293629271713272839183b263b37293628652863265328132513292712130)) = box12112_30_gram287_run0 := by decide +kernel

private theorem box12112_30_gram287_run : box12112_30_gram285_right.bind (run row12112Orientation.signs 25 0xb132b372b263b372b263b37292719183b263b37293629271713272839183b263b37293628652863265328132513292712130) = box12112_30_gram287_run0 :=
  box12112_30_gram287_run0_eq

private def box12112_30_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram287_run0 0 0 3 6 (4211157207408) false).map Grid.toRows)
private def box12112_30_gram287_left : Option (Grid 12) := box12112_30_gram287_leftRows.map Grid.ofRows
private theorem box12112_30_gram287_left_eq : splitChild? row12112Orientation.signs box12112_30_gram287_run0 0 0 3 6 (4211157207408) false = box12112_30_gram287_left := by decide +kernel

private def box12112_30_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram287_run0 0 0 3 6 (4211157207408) true).map Grid.toRows)
private def box12112_30_gram287_right : Option (Grid 12) := box12112_30_gram287_rightRows.map Grid.ofRows
private theorem box12112_30_gram287_right_eq : splitChild? row12112Orientation.signs box12112_30_gram287_run0 0 0 3 6 (4211157207408) true = box12112_30_gram287_right := by decide +kernel

private def box12112_30_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram287_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183936251ba9286b1a5a1949183b563936286326532))).map Grid.toRows)
private def box12112_30_gram288_run0 : Option (Grid 12) := box12112_30_gram288_run0Rows.map Grid.ofRows
private theorem box12112_30_gram288_run0_eq : (box12112_30_gram287_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183936251ba9286b1a5a1949183b563936286326532)) = box12112_30_gram288_run0 := by decide +kernel

private theorem box12112_30_gram288_run : box12112_30_gram287_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183936251ba9286b1a5a1949183b563936286326532) = box12112_30_gram288_run0 :=
  box12112_30_gram288_run0_eq

def box12112_30_gram288 : Tree 12 := .close 13 0xb1a5a1949183936251ba9286b1a5a1949183b563936286326532
private theorem box12112_30_gram288_checked : box12112_30_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram288_run (by decide +kernel)

private def box12112_30_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram287_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b3729362b132927151ba9286b1a5a19491838673b563b263936276326532))).map Grid.toRows)
private def box12112_30_gram289_run0 : Option (Grid 12) := box12112_30_gram289_run0Rows.map Grid.ofRows
private theorem box12112_30_gram289_run0_eq : (box12112_30_gram287_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b3729362b132927151ba9286b1a5a19491838673b563b263936276326532)) = box12112_30_gram289_run0 := by decide +kernel

private theorem box12112_30_gram289_run : box12112_30_gram287_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b3729362b132927151ba9286b1a5a19491838673b563b263936276326532) = box12112_30_gram289_run0 :=
  box12112_30_gram289_run0_eq

def box12112_30_gram289 : Tree 12 := .close 19 0xb1a5a1949183b563b3729362b132927151ba9286b1a5a19491838673b563b263936276326532
private theorem box12112_30_gram289_checked : box12112_30_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram289_run (by decide +kernel)

def box12112_30_gram287 : Tree 12 := .split 25 0xb132b372b263b372b263b37292719183b263b37293629271713272839183b263b37293628652863265328132513292712130 3 6 (4211157207408) box12112_30_gram288 box12112_30_gram289
private theorem box12112_30_gram287_checked : box12112_30_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram287_run box12112_30_gram287_left_eq box12112_30_gram287_right_eq box12112_30_gram288_checked box12112_30_gram289_checked

def box12112_30_gram285 : Tree 12 := .split 10 0xb263b372b263b372b263b372b165b26372838652 2 3 (35853926302227) box12112_30_gram286 box12112_30_gram287
private theorem box12112_30_gram285_checked : box12112_30_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram285_run box12112_30_gram285_left_eq box12112_30_gram285_right_eq box12112_30_gram286_checked box12112_30_gram287_checked

def box12112_30_gram275 : Tree 12 := .split 0 0x0 2 8 (-153377337276482) box12112_30_gram276 box12112_30_gram285
private theorem box12112_30_gram275_checked : box12112_30_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram275_run box12112_30_gram275_left_eq box12112_30_gram275_right_eq box12112_30_gram276_checked box12112_30_gram285_checked

private def box12112_30_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram274_right.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_30_gram290_run0 : Option (Grid 12) := box12112_30_gram290_run0Rows.map Grid.ofRows
private theorem box12112_30_gram290_run0_eq : (box12112_30_gram274_right.bind (run row12112Orientation.signs 1 0xb165)) = box12112_30_gram290_run0 := by decide +kernel

private theorem box12112_30_gram290_run : box12112_30_gram274_right.bind (run row12112Orientation.signs 1 0xb165) = box12112_30_gram290_run0 :=
  box12112_30_gram290_run0_eq

private def box12112_30_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram290_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram290_left : Option (Grid 12) := box12112_30_gram290_leftRows.map Grid.ofRows
private theorem box12112_30_gram290_left_eq : splitChild? row12112Orientation.signs box12112_30_gram290_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram290_left := by decide +kernel

private def box12112_30_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram290_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram290_right : Option (Grid 12) := box12112_30_gram290_rightRows.map Grid.ofRows
private theorem box12112_30_gram290_right_eq : splitChild? row12112Orientation.signs box12112_30_gram290_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram290_right := by decide +kernel

private def box12112_30_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram290_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082))).map Grid.toRows)
private def box12112_30_gram291_run0 : Option (Grid 12) := box12112_30_gram291_run0Rows.map Grid.ofRows
private theorem box12112_30_gram291_run0_eq : (box12112_30_gram290_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082)) = box12112_30_gram291_run0 := by decide +kernel

private theorem box12112_30_gram291_run : box12112_30_gram290_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082) = box12112_30_gram291_run0 :=
  box12112_30_gram291_run0_eq

private def box12112_30_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram291_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram291_left : Option (Grid 12) := box12112_30_gram291_leftRows.map Grid.ofRows
private theorem box12112_30_gram291_left_eq : splitChild? row12112Orientation.signs box12112_30_gram291_run0 0 0 2 3 (35853926302227) false = box12112_30_gram291_left := by decide +kernel

private def box12112_30_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram291_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram291_right : Option (Grid 12) := box12112_30_gram291_rightRows.map Grid.ofRows
private theorem box12112_30_gram291_right_eq : splitChild? row12112Orientation.signs box12112_30_gram291_run0 0 0 2 3 (35853926302227) true = box12112_30_gram291_right := by decide +kernel

private def box12112_30_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram291_left.bind (run row12112Orientation.signs 8 0xb372a05242107283b263506286322130))).map Grid.toRows)
private def box12112_30_gram292_run0 : Option (Grid 12) := box12112_30_gram292_run0Rows.map Grid.ofRows
private theorem box12112_30_gram292_run0_eq : (box12112_30_gram291_left.bind (run row12112Orientation.signs 8 0xb372a05242107283b263506286322130)) = box12112_30_gram292_run0 := by decide +kernel

private theorem box12112_30_gram292_run : box12112_30_gram291_left.bind (run row12112Orientation.signs 8 0xb372a05242107283b263506286322130) = box12112_30_gram292_run0 :=
  box12112_30_gram292_run0_eq

private def box12112_30_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram292_run0 0 0 3 6 (15942756206754) false).map Grid.toRows)
private def box12112_30_gram292_left : Option (Grid 12) := box12112_30_gram292_leftRows.map Grid.ofRows
private theorem box12112_30_gram292_left_eq : splitChild? row12112Orientation.signs box12112_30_gram292_run0 0 0 3 6 (15942756206754) false = box12112_30_gram292_left := by decide +kernel

private def box12112_30_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram292_run0 0 0 3 6 (15942756206754) true).map Grid.toRows)
private def box12112_30_gram292_right : Option (Grid 12) := box12112_30_gram292_rightRows.map Grid.ofRows
private theorem box12112_30_gram292_right_eq : splitChild? row12112Orientation.signs box12112_30_gram292_run0 0 0 3 6 (15942756206754) true = box12112_30_gram292_right := by decide +kernel

private def box12112_30_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram292_left.bind (run row12112Orientation.signs 16 0xb372b1324310405154bab563b263b063b37272857563b2635163763265326132))).map Grid.toRows)
private def box12112_30_gram293_run0 : Option (Grid 12) := box12112_30_gram293_run0Rows.map Grid.ofRows
private theorem box12112_30_gram293_run0_eq : (box12112_30_gram292_left.bind (run row12112Orientation.signs 16 0xb372b1324310405154bab563b263b063b37272857563b2635163763265326132)) = box12112_30_gram293_run0 := by decide +kernel

private theorem box12112_30_gram293_run : box12112_30_gram292_left.bind (run row12112Orientation.signs 16 0xb372b1324310405154bab563b263b063b37272857563b2635163763265326132) = box12112_30_gram293_run0 :=
  box12112_30_gram293_run0_eq

private def box12112_30_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram293_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram293_left : Option (Grid 12) := box12112_30_gram293_leftRows.map Grid.ofRows
private theorem box12112_30_gram293_left_eq : splitChild? row12112Orientation.signs box12112_30_gram293_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram293_left := by decide +kernel

private def box12112_30_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram293_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram293_right : Option (Grid 12) := box12112_30_gram293_rightRows.map Grid.ofRows
private theorem box12112_30_gram293_right_eq : splitChild? row12112Orientation.signs box12112_30_gram293_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram293_right := by decide +kernel

private def box12112_30_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram293_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b5635163b872b372917265327132a150a0b89286a8b5728575837283816351635382b082508280628652b8328632))).map Grid.toRows)
private def box12112_30_gram294_run0 : Option (Grid 12) := box12112_30_gram294_run0Rows.map Grid.ofRows
private theorem box12112_30_gram294_run0_eq : (box12112_30_gram293_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b5635163b872b372917265327132a150a0b89286a8b5728575837283816351635382b082508280628652b8328632)) = box12112_30_gram294_run0 := by decide +kernel

private theorem box12112_30_gram294_run : box12112_30_gram293_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5a194b5635163b872b372917265327132a150a0b89286a8b5728575837283816351635382b082508280628652b8328632) = box12112_30_gram294_run0 :=
  box12112_30_gram294_run0_eq

def box12112_30_gram294 : Tree 12 := .close 28 0x51baa1b8a8b5b1a5a194b5635163b872b372917265327132a150a0b89286a8b5728575837283816351635382b082508280628652b8328632
private theorem box12112_30_gram294_checked : box12112_30_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram294_run (by decide +kernel)

private def box12112_30_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram293_right.bind (run row12112Orientation.signs 31 0x81966194917474b2b4327432743164314231431043b24251405154bab563b2638163b37291728632b4327132425154ba92867283b5635163538250828652))).map Grid.toRows)
private def box12112_30_gram295_run0 : Option (Grid 12) := box12112_30_gram295_run0Rows.map Grid.ofRows
private theorem box12112_30_gram295_run0_eq : (box12112_30_gram293_right.bind (run row12112Orientation.signs 31 0x81966194917474b2b4327432743164314231431043b24251405154bab563b2638163b37291728632b4327132425154ba92867283b5635163538250828652)) = box12112_30_gram295_run0 := by decide +kernel

private theorem box12112_30_gram295_run : box12112_30_gram293_right.bind (run row12112Orientation.signs 31 0x81966194917474b2b4327432743164314231431043b24251405154bab563b2638163b37291728632b4327132425154ba92867283b5635163538250828652) = box12112_30_gram295_run0 :=
  box12112_30_gram295_run0_eq

def box12112_30_gram295 : Tree 12 := .close 31 0x81966194917474b2b4327432743164314231431043b24251405154bab563b2638163b37291728632b4327132425154ba92867283b5635163538250828652
private theorem box12112_30_gram295_checked : box12112_30_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram295_run (by decide +kernel)

def box12112_30_gram293 : Tree 12 := .split 16 0xb372b1324310405154bab563b263b063b37272857563b2635163763265326132 2 8 (-158991017518431) box12112_30_gram294 box12112_30_gram295
private theorem box12112_30_gram293_checked : box12112_30_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram293_run box12112_30_gram293_left_eq box12112_30_gram293_right_eq box12112_30_gram294_checked box12112_30_gram295_checked

private def box12112_30_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram292_right.bind (run row12112Orientation.signs 32 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b13274316431423140314310b26343b2b3724251405154bab4324251431054bab563b263b3727132405154ba92867285b5637563b263816351638652763265326132))).map Grid.toRows)
private def box12112_30_gram296_run0 : Option (Grid 12) := box12112_30_gram296_run0Rows.map Grid.ofRows
private theorem box12112_30_gram296_run0_eq : (box12112_30_gram292_right.bind (run row12112Orientation.signs 32 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b13274316431423140314310b26343b2b3724251405154bab4324251431054bab563b263b3727132405154ba92867285b5637563b263816351638652763265326132)) = box12112_30_gram296_run0 := by decide +kernel

private def box12112_30_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram296_run0.bind (run row12112Orientation.signs 16 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b132))).map Grid.toRows)
private def box12112_30_gram296_run32 : Option (Grid 12) := box12112_30_gram296_run32Rows.map Grid.ofRows
private theorem box12112_30_gram296_run32_eq : (box12112_30_gram296_run0.bind (run row12112Orientation.signs 16 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b132)) = box12112_30_gram296_run32 := by decide +kernel

private theorem box12112_30_gram296_run : box12112_30_gram292_right.bind (run row12112Orientation.signs 48 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b13274316431423140314310b26343b2b3724251405154bab4324251431054bab563b263b3727132405154ba92867285b5637563b263816351638652763265326132) = box12112_30_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b13274316431423140314310b26343b2b3724251405154bab4324251431054bab563b263b3727132405154ba92867285b5637563b263816351638652763265326132 box12112_30_gram296_run0_eq (box12112_30_gram296_run32_eq)

def box12112_30_gram296 : Tree 12 := .close 48 0xb1a4a194a15491839362b4329271431054ba42969274917474b2b4327432b13274316431423140314310b26343b2b3724251405154bab4324251431054bab563b263b3727132405154ba92867285b5637563b263816351638652763265326132
private theorem box12112_30_gram296_checked : box12112_30_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram296_run (by decide +kernel)

def box12112_30_gram292 : Tree 12 := .split 8 0xb372a05242107283b263506286322130 3 6 (15942756206754) box12112_30_gram293 box12112_30_gram296
private theorem box12112_30_gram292_checked : box12112_30_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram292_run box12112_30_gram292_left_eq box12112_30_gram292_right_eq box12112_30_gram293_checked box12112_30_gram296_checked

private def box12112_30_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram291_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130))).map Grid.toRows)
private def box12112_30_gram297_run0 : Option (Grid 12) := box12112_30_gram297_run0Rows.map Grid.ofRows
private theorem box12112_30_gram297_run0_eq : (box12112_30_gram291_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130)) = box12112_30_gram297_run0 := by decide +kernel

private theorem box12112_30_gram297_run : box12112_30_gram291_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130) = box12112_30_gram297_run0 :=
  box12112_30_gram297_run0_eq

def box12112_30_gram297 : Tree 12 := .close 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130
private theorem box12112_30_gram297_checked : box12112_30_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram297_run (by decide +kernel)

def box12112_30_gram291 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b37271327285b263b372917275327283b2635082 2 3 (35853926302227) box12112_30_gram292 box12112_30_gram297
private theorem box12112_30_gram291_checked : box12112_30_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram291_run box12112_30_gram291_left_eq box12112_30_gram291_right_eq box12112_30_gram292_checked box12112_30_gram297_checked

private def box12112_30_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram290_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b372b263b3727283b2635082))).map Grid.toRows)
private def box12112_30_gram298_run0 : Option (Grid 12) := box12112_30_gram298_run0Rows.map Grid.ofRows
private theorem box12112_30_gram298_run0_eq : (box12112_30_gram290_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b372b263b3727283b2635082)) = box12112_30_gram298_run0 := by decide +kernel

private theorem box12112_30_gram298_run : box12112_30_gram290_right.bind (run row12112Orientation.signs 12 0xb372b263b372b263b372b263b372b263b3727283b2635082) = box12112_30_gram298_run0 :=
  box12112_30_gram298_run0_eq

private def box12112_30_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram298_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram298_left : Option (Grid 12) := box12112_30_gram298_leftRows.map Grid.ofRows
private theorem box12112_30_gram298_left_eq : splitChild? row12112Orientation.signs box12112_30_gram298_run0 0 0 2 3 (35853926302227) false = box12112_30_gram298_left := by decide +kernel

private def box12112_30_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram298_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram298_right : Option (Grid 12) := box12112_30_gram298_rightRows.map Grid.ofRows
private theorem box12112_30_gram298_right_eq : splitChild? row12112Orientation.signs box12112_30_gram298_run0 0 0 2 3 (35853926302227) true = box12112_30_gram298_right := by decide +kernel

private def box12112_30_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram298_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251405154baa2b8a8b5a3b5a285b873b563b263b372b832b4324251421054baa3b67283b563b26351635382b372653261322130))).map Grid.toRows)
private def box12112_30_gram299_run0 : Option (Grid 12) := box12112_30_gram299_run0Rows.map Grid.ofRows
private theorem box12112_30_gram299_run0_eq : (box12112_30_gram298_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251405154baa2b8a8b5a3b5a285b873b563b263b372b832b4324251421054baa3b67283b563b26351635382b372653261322130)) = box12112_30_gram299_run0 := by decide +kernel

private def box12112_30_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram299_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_30_gram299_run32 : Option (Grid 12) := box12112_30_gram299_run32Rows.map Grid.ofRows
private theorem box12112_30_gram299_run32_eq : (box12112_30_gram299_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_30_gram299_run32 := by decide +kernel

private theorem box12112_30_gram299_run : box12112_30_gram298_left.bind (run row12112Orientation.signs 34 0xb1a4b432b132a132a341431043b2a1524251405154baa2b8a8b5a3b5a285b873b563b263b372b832b4324251421054baa3b67283b563b26351635382b372653261322130) = box12112_30_gram299_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a132a341431043b2a1524251405154baa2b8a8b5a3b5a285b873b563b263b372b832b4324251421054baa3b67283b563b26351635382b372653261322130 box12112_30_gram299_run0_eq (box12112_30_gram299_run32_eq)

def box12112_30_gram299 : Tree 12 := .close 34 0xb1a4b432b132a132a341431043b2a1524251405154baa2b8a8b5a3b5a285b873b563b263b372b832b4324251421054baa3b67283b563b26351635382b372653261322130
private theorem box12112_30_gram299_checked : box12112_30_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram299_run (by decide +kernel)

private def box12112_30_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram298_right.bind (run row12112Orientation.signs 32 0xb1a551bab1a5a1949183b563b3729362b1329271a150a0b8a8b59183b563b263b37293628062b832b032927191838673b263b372936276327132a0b67283b263b0635062a632653281325132603292712130))).map Grid.toRows)
private def box12112_30_gram300_run0 : Option (Grid 12) := box12112_30_gram300_run0Rows.map Grid.ofRows
private theorem box12112_30_gram300_run0_eq : (box12112_30_gram298_right.bind (run row12112Orientation.signs 32 0xb1a551bab1a5a1949183b563b3729362b1329271a150a0b8a8b59183b563b263b37293628062b832b032927191838673b263b372936276327132a0b67283b263b0635062a632653281325132603292712130)) = box12112_30_gram300_run0 := by decide +kernel

private def box12112_30_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram300_run0.bind (run row12112Orientation.signs 9 0xb1a551bab1a5a1949183b563b3729362b132))).map Grid.toRows)
private def box12112_30_gram300_run32 : Option (Grid 12) := box12112_30_gram300_run32Rows.map Grid.ofRows
private theorem box12112_30_gram300_run32_eq : (box12112_30_gram300_run0.bind (run row12112Orientation.signs 9 0xb1a551bab1a5a1949183b563b3729362b132)) = box12112_30_gram300_run32 := by decide +kernel

private theorem box12112_30_gram300_run : box12112_30_gram298_right.bind (run row12112Orientation.signs 41 0xb1a551bab1a5a1949183b563b3729362b1329271a150a0b8a8b59183b563b263b37293628062b832b032927191838673b263b372936276327132a0b67283b263b0635062a632653281325132603292712130) = box12112_30_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a551bab1a5a1949183b563b3729362b1329271a150a0b8a8b59183b563b263b37293628062b832b032927191838673b263b372936276327132a0b67283b263b0635062a632653281325132603292712130 box12112_30_gram300_run0_eq (box12112_30_gram300_run32_eq)

def box12112_30_gram300 : Tree 12 := .close 41 0xb1a551bab1a5a1949183b563b3729362b1329271a150a0b8a8b59183b563b263b37293628062b832b032927191838673b263b372936276327132a0b67283b263b0635062a632653281325132603292712130
private theorem box12112_30_gram300_checked : box12112_30_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram300_run (by decide +kernel)

def box12112_30_gram298 : Tree 12 := .split 12 0xb372b263b372b263b372b263b372b263b3727283b2635082 2 3 (35853926302227) box12112_30_gram299 box12112_30_gram300
private theorem box12112_30_gram298_checked : box12112_30_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram298_run box12112_30_gram298_left_eq box12112_30_gram298_right_eq box12112_30_gram299_checked box12112_30_gram300_checked

def box12112_30_gram290 : Tree 12 := .split 1 0xb165 2 8 (-153377337276482) box12112_30_gram291 box12112_30_gram298
private theorem box12112_30_gram290_checked : box12112_30_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram290_run box12112_30_gram290_left_eq box12112_30_gram290_right_eq box12112_30_gram291_checked box12112_30_gram298_checked

def box12112_30_gram274 : Tree 12 := .split 9 0x728575327285753272857563763272836532 3 6 (10076956707081) box12112_30_gram275 box12112_30_gram290
theorem box12112_30_gram274_checked : box12112_30_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram274_run box12112_30_gram274_left_eq box12112_30_gram274_right_eq box12112_30_gram275_checked box12112_30_gram290_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

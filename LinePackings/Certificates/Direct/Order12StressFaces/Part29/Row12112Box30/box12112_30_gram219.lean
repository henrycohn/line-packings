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
private def box12112_30_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram199_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_30_gram219_run0 : Option (Grid 12) := box12112_30_gram219_run0Rows.map Grid.ofRows
private theorem box12112_30_gram219_run0_eq : (box12112_30_gram199_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_30_gram219_run0 := by decide +kernel

private theorem box12112_30_gram219_run : box12112_30_gram199_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_30_gram219_run0 :=
  box12112_30_gram219_run0_eq

private def box12112_30_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram219_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram219_left : Option (Grid 12) := box12112_30_gram219_leftRows.map Grid.ofRows
private theorem box12112_30_gram219_left_eq : splitChild? row12112Orientation.signs box12112_30_gram219_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram219_left := by decide +kernel

private def box12112_30_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram219_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram219_right : Option (Grid 12) := box12112_30_gram219_rightRows.map Grid.ofRows
private theorem box12112_30_gram219_right_eq : splitChild? row12112Orientation.signs box12112_30_gram219_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram219_right := by decide +kernel

private def box12112_30_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram219_left.bind (run row12112Orientation.signs 12 0xb387928672858673b86375327132b3877283b86350828632))).map Grid.toRows)
private def box12112_30_gram220_run0 : Option (Grid 12) := box12112_30_gram220_run0Rows.map Grid.ofRows
private theorem box12112_30_gram220_run0_eq : (box12112_30_gram219_left.bind (run row12112Orientation.signs 12 0xb387928672858673b86375327132b3877283b86350828632)) = box12112_30_gram220_run0 := by decide +kernel

private theorem box12112_30_gram220_run : box12112_30_gram219_left.bind (run row12112Orientation.signs 12 0xb387928672858673b86375327132b3877283b86350828632) = box12112_30_gram220_run0 :=
  box12112_30_gram220_run0_eq

private def box12112_30_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram220_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram220_left : Option (Grid 12) := box12112_30_gram220_leftRows.map Grid.ofRows
private theorem box12112_30_gram220_left_eq : splitChild? row12112Orientation.signs box12112_30_gram220_run0 0 0 2 3 (35853926302227) false = box12112_30_gram220_left := by decide +kernel

private def box12112_30_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram220_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram220_right : Option (Grid 12) := box12112_30_gram220_rightRows.map Grid.ofRows
private theorem box12112_30_gram220_right_eq : splitChild? row12112Orientation.signs box12112_30_gram220_run0 0 0 2 3 (35853926302227) true = box12112_30_gram220_right := by decide +kernel

private def box12112_30_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram220_left.bind (run row12112Orientation.signs 4 0x7283865265322130))).map Grid.toRows)
private def box12112_30_gram221_run0 : Option (Grid 12) := box12112_30_gram221_run0Rows.map Grid.ofRows
private theorem box12112_30_gram221_run0_eq : (box12112_30_gram220_left.bind (run row12112Orientation.signs 4 0x7283865265322130)) = box12112_30_gram221_run0 := by decide +kernel

private theorem box12112_30_gram221_run : box12112_30_gram220_left.bind (run row12112Orientation.signs 4 0x7283865265322130) = box12112_30_gram221_run0 :=
  box12112_30_gram221_run0_eq

private def box12112_30_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram221_run0 0 0 3 6 (-7520441791939) false).map Grid.toRows)
private def box12112_30_gram221_left : Option (Grid 12) := box12112_30_gram221_leftRows.map Grid.ofRows
private theorem box12112_30_gram221_left_eq : splitChild? row12112Orientation.signs box12112_30_gram221_run0 0 0 3 6 (-7520441791939) false = box12112_30_gram221_left := by decide +kernel

private def box12112_30_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram221_run0 0 0 3 6 (-7520441791939) true).map Grid.toRows)
private def box12112_30_gram221_right : Option (Grid 12) := box12112_30_gram221_rightRows.map Grid.ofRows
private theorem box12112_30_gram221_right_eq : splitChild? row12112Orientation.signs box12112_30_gram221_run0 0 0 3 6 (-7520441791939) true = box12112_30_gram221_right := by decide +kernel

private def box12112_30_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram221_left.bind (run row12112Orientation.signs 31 0xb863b263b372b263b372b263b372b263b372b263b163b372b263b372a194b263b372b2639172a05271329286b37672857563506286327632653261326032))).map Grid.toRows)
private def box12112_30_gram222_run0 : Option (Grid 12) := box12112_30_gram222_run0Rows.map Grid.ofRows
private theorem box12112_30_gram222_run0_eq : (box12112_30_gram221_left.bind (run row12112Orientation.signs 31 0xb863b263b372b263b372b263b372b263b372b263b163b372b263b372a194b263b372b2639172a05271329286b37672857563506286327632653261326032)) = box12112_30_gram222_run0 := by decide +kernel

private theorem box12112_30_gram222_run : box12112_30_gram221_left.bind (run row12112Orientation.signs 31 0xb863b263b372b263b372b263b372b263b372b263b163b372b263b372a194b263b372b2639172a05271329286b37672857563506286327632653261326032) = box12112_30_gram222_run0 :=
  box12112_30_gram222_run0_eq

private def box12112_30_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram222_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram222_left : Option (Grid 12) := box12112_30_gram222_leftRows.map Grid.ofRows
private theorem box12112_30_gram222_left_eq : splitChild? row12112Orientation.signs box12112_30_gram222_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram222_left := by decide +kernel

private def box12112_30_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram222_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram222_right : Option (Grid 12) := box12112_30_gram222_rightRows.map Grid.ofRows
private theorem box12112_30_gram222_right_eq : splitChild? row12112Orientation.signs box12112_30_gram222_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram222_right := by decide +kernel

private def box12112_30_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram222_left.bind (run row12112Orientation.signs 30 0x51baa15051baa0b8a8b5b1a5a194b5635163b063b872b372a17291726532b1327132a0519286a2857285758372835163a7b265825382508286328032))).map Grid.toRows)
private def box12112_30_gram223_run0 : Option (Grid 12) := box12112_30_gram223_run0Rows.map Grid.ofRows
private theorem box12112_30_gram223_run0_eq : (box12112_30_gram222_left.bind (run row12112Orientation.signs 30 0x51baa15051baa0b8a8b5b1a5a194b5635163b063b872b372a17291726532b1327132a0519286a2857285758372835163a7b265825382508286328032)) = box12112_30_gram223_run0 := by decide +kernel

private theorem box12112_30_gram223_run : box12112_30_gram222_left.bind (run row12112Orientation.signs 30 0x51baa15051baa0b8a8b5b1a5a194b5635163b063b872b372a17291726532b1327132a0519286a2857285758372835163a7b265825382508286328032) = box12112_30_gram223_run0 :=
  box12112_30_gram223_run0_eq

def box12112_30_gram223 : Tree 12 := .close 30 0x51baa15051baa0b8a8b5b1a5a194b5635163b063b872b372a17291726532b1327132a0519286a2857285758372835163a7b265825382508286328032
private theorem box12112_30_gram223_checked : box12112_30_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram223_run (by decide +kernel)

private def box12112_30_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram222_right.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b2635163b063b872b3729172863265327132b032a05192867283b263516353825082b37286528032))).map Grid.toRows)
private def box12112_30_gram224_run0 : Option (Grid 12) := box12112_30_gram224_run0Rows.map Grid.ofRows
private theorem box12112_30_gram224_run0_eq : (box12112_30_gram222_right.bind (run row12112Orientation.signs 32 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b2635163b063b872b3729172863265327132b032a05192867283b263516353825082b37286528032)) = box12112_30_gram224_run0 := by decide +kernel

private def box12112_30_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram224_run0.bind (run row12112Orientation.signs 31 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263))).map Grid.toRows)
private def box12112_30_gram224_run32 : Option (Grid 12) := box12112_30_gram224_run32Rows.map Grid.ofRows
private theorem box12112_30_gram224_run32_eq : (box12112_30_gram224_run0.bind (run row12112Orientation.signs 31 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263)) = box12112_30_gram224_run32 := by decide +kernel

private theorem box12112_30_gram224_run : box12112_30_gram222_right.bind (run row12112Orientation.signs 63 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b2635163b063b872b3729172863265327132b032a05192867283b263516353825082b37286528032) = box12112_30_gram224_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b2635163b063b872b3729172863265327132b032a05192867283b263516353825082b37286528032 box12112_30_gram224_run0_eq (box12112_30_gram224_run32_eq)

def box12112_30_gram224 : Tree 12 := .close 63 0x10a3a063a653a3b2a372a2b1a251a051a3215321a150a31051baa0b8a3b7a8b5b1a5b563b263b372b132a051a721a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b2635163b063b872b3729172863265327132b032a05192867283b263516353825082b37286528032
private theorem box12112_30_gram224_checked : box12112_30_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram224_run (by decide +kernel)

def box12112_30_gram222 : Tree 12 := .split 31 0xb863b263b372b263b372b263b372b263b372b263b163b372b263b372a194b263b372b2639172a05271329286b37672857563506286327632653261326032 2 8 (-158991017518431) box12112_30_gram223 box12112_30_gram224
private theorem box12112_30_gram222_checked : box12112_30_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram222_run box12112_30_gram222_left_eq box12112_30_gram222_right_eq box12112_30_gram223_checked box12112_30_gram224_checked

private def box12112_30_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram221_right.bind (run row12112Orientation.signs 25 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3767285756350627632653261326032))).map Grid.toRows)
private def box12112_30_gram225_run0 : Option (Grid 12) := box12112_30_gram225_run0Rows.map Grid.ofRows
private theorem box12112_30_gram225_run0_eq : (box12112_30_gram221_right.bind (run row12112Orientation.signs 25 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3767285756350627632653261326032)) = box12112_30_gram225_run0 := by decide +kernel

private theorem box12112_30_gram225_run : box12112_30_gram221_right.bind (run row12112Orientation.signs 25 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3767285756350627632653261326032) = box12112_30_gram225_run0 :=
  box12112_30_gram225_run0_eq

private def box12112_30_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram225_run0 0 0 2 8 (-158991017518431) false).map Grid.toRows)
private def box12112_30_gram225_left : Option (Grid 12) := box12112_30_gram225_leftRows.map Grid.ofRows
private theorem box12112_30_gram225_left_eq : splitChild? row12112Orientation.signs box12112_30_gram225_run0 0 0 2 8 (-158991017518431) false = box12112_30_gram225_left := by decide +kernel

private def box12112_30_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram225_run0 0 0 2 8 (-158991017518431) true).map Grid.toRows)
private def box12112_30_gram225_right : Option (Grid 12) := box12112_30_gram225_rightRows.map Grid.ofRows
private theorem box12112_30_gram225_right_eq : splitChild? row12112Orientation.signs box12112_30_gram225_run0 0 0 2 8 (-158991017518431) true = box12112_30_gram225_right := by decide +kernel

private def box12112_30_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram225_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b892867285a0857583728381635163b06353825082b83286328032))).map Grid.toRows)
private def box12112_30_gram226_run0 : Option (Grid 12) := box12112_30_gram226_run0Rows.map Grid.ofRows
private theorem box12112_30_gram226_run0_eq : (box12112_30_gram225_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b892867285a0857583728381635163b06353825082b83286328032)) = box12112_30_gram226_run0 := by decide +kernel

private theorem box12112_30_gram226_run : box12112_30_gram225_left.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b892867285a0857583728381635163b06353825082b83286328032) = box12112_30_gram226_run0 :=
  box12112_30_gram226_run0_eq

def box12112_30_gram226 : Tree 12 := .close 27 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b892867285a0857583728381635163b06353825082b83286328032
private theorem box12112_30_gram226_checked : box12112_30_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram226_run (by decide +kernel)

private def box12112_30_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram225_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b26381635163b063b872b37291728632653271329286a0857283b26353825082b37286528032))).map Grid.toRows)
private def box12112_30_gram227_run0 : Option (Grid 12) := box12112_30_gram227_run0Rows.map Grid.ofRows
private theorem box12112_30_gram227_run0_eq : (box12112_30_gram225_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b26381635163b063b872b37291728632653271329286a0857283b26353825082b37286528032)) = box12112_30_gram227_run0 := by decide +kernel

private def box12112_30_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram227_run0.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563))).map Grid.toRows)
private def box12112_30_gram227_run32 : Option (Grid 12) := box12112_30_gram227_run32Rows.map Grid.ofRows
private theorem box12112_30_gram227_run32_eq : (box12112_30_gram227_run0.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563)) = box12112_30_gram227_run32 := by decide +kernel

private theorem box12112_30_gram227_run : box12112_30_gram225_right.bind (run row12112Orientation.signs 47 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b26381635163b063b872b37291728632653271329286a0857283b26353825082b37286528032) = box12112_30_gram227_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b26381635163b063b872b37291728632653271329286a0857283b26353825082b37286528032 box12112_30_gram227_run0_eq (box12112_30_gram227_run32_eq)

def box12112_30_gram227 : Tree 12 := .close 47 0x51baa1b8a8b5b1a5b563b872b372b132a15051baa0b8a8b5b1a5a194b563b263b063b872b3729172b132a051a150a0b89286a8b5a194b563b26381635163b063b872b37291728632653271329286a0857283b26353825082b37286528032
private theorem box12112_30_gram227_checked : box12112_30_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram227_run (by decide +kernel)

def box12112_30_gram225 : Tree 12 := .split 25 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3767285756350627632653261326032 2 8 (-158991017518431) box12112_30_gram226 box12112_30_gram227
private theorem box12112_30_gram225_checked : box12112_30_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram225_run box12112_30_gram225_left_eq box12112_30_gram225_right_eq box12112_30_gram226_checked box12112_30_gram227_checked

def box12112_30_gram221 : Tree 12 := .split 4 0x7283865265322130 3 6 (-7520441791939) box12112_30_gram222 box12112_30_gram225
private theorem box12112_30_gram221_checked : box12112_30_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram221_run box12112_30_gram221_left_eq box12112_30_gram221_right_eq box12112_30_gram222_checked box12112_30_gram225_checked

private def box12112_30_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram220_right.bind (run row12112Orientation.signs 32 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b26353829362b162815286327632653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_30_gram228_run0 : Option (Grid 12) := box12112_30_gram228_run0Rows.map Grid.ofRows
private theorem box12112_30_gram228_run0_eq : (box12112_30_gram220_right.bind (run row12112Orientation.signs 32 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b26353829362b162815286327632653281327132613251328032603292712130)) = box12112_30_gram228_run0 := by decide +kernel

private def box12112_30_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram228_run0.bind (run row12112Orientation.signs 32 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032))).map Grid.toRows)
private def box12112_30_gram228_run32 : Option (Grid 12) := box12112_30_gram228_run32Rows.map Grid.ofRows
private theorem box12112_30_gram228_run32_eq : (box12112_30_gram228_run0.bind (run row12112Orientation.signs 32 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032)) = box12112_30_gram228_run32 := by decide +kernel

private def box12112_30_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram228_run32.bind (run row12112Orientation.signs 29 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387))).map Grid.toRows)
private def box12112_30_gram228_run64 : Option (Grid 12) := box12112_30_gram228_run64Rows.map Grid.ofRows
private theorem box12112_30_gram228_run64_eq : (box12112_30_gram228_run32.bind (run row12112Orientation.signs 29 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387)) = box12112_30_gram228_run64 := by decide +kernel

private theorem box12112_30_gram228_run : box12112_30_gram220_right.bind (run row12112Orientation.signs 93 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b26353829362b162815286327632653281327132613251328032603292712130) = box12112_30_gram228_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b26353829362b162815286327632653281327132613251328032603292712130 box12112_30_gram228_run0_eq (run_from_eq row12112Orientation.signs 32 29 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032 box12112_30_gram228_run32_eq (box12112_30_gram228_run64_eq))

def box12112_30_gram228 : Tree 12 := .close 93 0x8071703171baa1b78196b1a46194a1648673a653a372b172a172a6327632b432b1326491648142814361a251a721a321849064804210a3b7b387a19491837183b263a1729362849143914081a3719271a251a941a721b870b38781969286728591837183b8738673b063b372a172936290627632753271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b26353829362b162815286327632653281327132613251328032603292712130
private theorem box12112_30_gram228_checked : box12112_30_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram220_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram228_run (by decide +kernel)

def box12112_30_gram220 : Tree 12 := .split 12 0xb387928672858673b86375327132b3877283b86350828632 2 3 (35853926302227) box12112_30_gram221 box12112_30_gram228
private theorem box12112_30_gram220_checked : box12112_30_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram220_run box12112_30_gram220_left_eq box12112_30_gram220_right_eq box12112_30_gram221_checked box12112_30_gram228_checked

private def box12112_30_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram219_right.bind (run row12112Orientation.signs 3 0x728350828652))).map Grid.toRows)
private def box12112_30_gram229_run0 : Option (Grid 12) := box12112_30_gram229_run0Rows.map Grid.ofRows
private theorem box12112_30_gram229_run0_eq : (box12112_30_gram219_right.bind (run row12112Orientation.signs 3 0x728350828652)) = box12112_30_gram229_run0 := by decide +kernel

private theorem box12112_30_gram229_run : box12112_30_gram219_right.bind (run row12112Orientation.signs 3 0x728350828652) = box12112_30_gram229_run0 :=
  box12112_30_gram229_run0_eq

private def box12112_30_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram229_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram229_left : Option (Grid 12) := box12112_30_gram229_leftRows.map Grid.ofRows
private theorem box12112_30_gram229_left_eq : splitChild? row12112Orientation.signs box12112_30_gram229_run0 0 0 2 3 (35853926302227) false = box12112_30_gram229_left := by decide +kernel

private def box12112_30_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram229_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram229_right : Option (Grid 12) := box12112_30_gram229_rightRows.map Grid.ofRows
private theorem box12112_30_gram229_right_eq : splitChild? row12112Orientation.signs box12112_30_gram229_run0 0 0 2 3 (35853926302227) true = box12112_30_gram229_right := by decide +kernel

private def box12112_30_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram229_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a25343b2a1524251405154baa3b5a285b432425154baa3b6a8b5b563b263b372b832b263b163b372b2635163b372653251324210b2767683728353828632613250322130))).map Grid.toRows)
private def box12112_30_gram230_run0 : Option (Grid 12) := box12112_30_gram230_run0Rows.map Grid.ofRows
private theorem box12112_30_gram230_run0_eq : (box12112_30_gram229_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a25343b2a1524251405154baa3b5a285b432425154baa3b6a8b5b563b263b372b832b263b163b372b2635163b372653251324210b2767683728353828632613250322130)) = box12112_30_gram230_run0 := by decide +kernel

private def box12112_30_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram230_run0.bind (run row12112Orientation.signs 8 0xb1a4b432b132a132a3414310a25343b2))).map Grid.toRows)
private def box12112_30_gram230_run32 : Option (Grid 12) := box12112_30_gram230_run32Rows.map Grid.ofRows
private theorem box12112_30_gram230_run32_eq : (box12112_30_gram230_run0.bind (run row12112Orientation.signs 8 0xb1a4b432b132a132a3414310a25343b2)) = box12112_30_gram230_run32 := by decide +kernel

private theorem box12112_30_gram230_run : box12112_30_gram229_left.bind (run row12112Orientation.signs 40 0xb1a4b432b132a132a3414310a25343b2a1524251405154baa3b5a285b432425154baa3b6a8b5b563b263b372b832b263b163b372b2635163b372653251324210b2767683728353828632613250322130) = box12112_30_gram230_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4b432b132a132a3414310a25343b2a1524251405154baa3b5a285b432425154baa3b6a8b5b563b263b372b832b263b163b372b2635163b372653251324210b2767683728353828632613250322130 box12112_30_gram230_run0_eq (box12112_30_gram230_run32_eq)

def box12112_30_gram230 : Tree 12 := .close 40 0xb1a4b432b132a132a3414310a25343b2a1524251405154baa3b5a285b432425154baa3b6a8b5b563b263b372b832b263b163b372b2635163b372653251324210b2767683728353828632613250322130
private theorem box12112_30_gram230_checked : box12112_30_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram230_run (by decide +kernel)

private def box12112_30_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram229_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183b263b063b372b263b37293629271b263b163b372b263b372b263b372713270329286b27672839183936250628652863276326532813251328032603292712130))).map Grid.toRows)
private def box12112_30_gram231_run0 : Option (Grid 12) := box12112_30_gram231_run0Rows.map Grid.ofRows
private theorem box12112_30_gram231_run0_eq : (box12112_30_gram229_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183b263b063b372b263b37293629271b263b163b372b263b372b263b372713270329286b27672839183936250628652863276326532813251328032603292712130)) = box12112_30_gram231_run0 := by decide +kernel

private def box12112_30_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram231_run0.bind (run row12112Orientation.signs 26 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183))).map Grid.toRows)
private def box12112_30_gram231_run32 : Option (Grid 12) := box12112_30_gram231_run32Rows.map Grid.ofRows
private theorem box12112_30_gram231_run32_eq : (box12112_30_gram231_run0.bind (run row12112Orientation.signs 26 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183)) = box12112_30_gram231_run32 := by decide +kernel

private theorem box12112_30_gram231_run : box12112_30_gram229_right.bind (run row12112Orientation.signs 58 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183b263b063b372b263b37293629271b263b163b372b263b372b263b372713270329286b27672839183936250628652863276326532813251328032603292712130) = box12112_30_gram231_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183b263b063b372b263b37293629271b263b163b372b263b372b263b372713270329286b27672839183936250628652863276326532813251328032603292712130 box12112_30_gram231_run0_eq (box12112_30_gram231_run32_eq)

private def box12112_30_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram231_run32 0 0 3 6 (-7520441791939) false).map Grid.toRows)
private def box12112_30_gram231_left : Option (Grid 12) := box12112_30_gram231_leftRows.map Grid.ofRows
private theorem box12112_30_gram231_left_eq : splitChild? row12112Orientation.signs box12112_30_gram231_run32 0 0 3 6 (-7520441791939) false = box12112_30_gram231_left := by decide +kernel

private def box12112_30_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram231_run32 0 0 3 6 (-7520441791939) true).map Grid.toRows)
private def box12112_30_gram231_right : Option (Grid 12) := box12112_30_gram231_rightRows.map Grid.ofRows
private theorem box12112_30_gram231_right_eq : splitChild? row12112Orientation.signs box12112_30_gram231_run32 0 0 3 6 (-7520441791939) true = box12112_30_gram231_right := by decide +kernel

private def box12112_30_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram231_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a15051baa0b8b1a5a1949183b563b3729362b132b0329271a051a15051baa0b89286a8b5b1a5a19491838673b863b563b263b3729362863276326532b132))).map Grid.toRows)
private def box12112_30_gram232_run0 : Option (Grid 12) := box12112_30_gram232_run0Rows.map Grid.ofRows
private theorem box12112_30_gram232_run0_eq : (box12112_30_gram231_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a15051baa0b8b1a5a1949183b563b3729362b132b0329271a051a15051baa0b89286a8b5b1a5a19491838673b863b563b263b3729362863276326532b132)) = box12112_30_gram232_run0 := by decide +kernel

private def box12112_30_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram232_run0.bind (run row12112Orientation.signs 5 0xa0525032a2b1a0515321))).map Grid.toRows)
private def box12112_30_gram232_run32 : Option (Grid 12) := box12112_30_gram232_run32Rows.map Grid.ofRows
private theorem box12112_30_gram232_run32_eq : (box12112_30_gram232_run0.bind (run row12112Orientation.signs 5 0xa0525032a2b1a0515321)) = box12112_30_gram232_run32 := by decide +kernel

private theorem box12112_30_gram232_run : box12112_30_gram231_left.bind (run row12112Orientation.signs 37 0xa0525032a2b1a05153215021a15051baa0b8b1a5a1949183b563b3729362b132b0329271a051a15051baa0b89286a8b5b1a5a19491838673b863b563b263b3729362863276326532b132) = box12112_30_gram232_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xa0525032a2b1a05153215021a15051baa0b8b1a5a1949183b563b3729362b132b0329271a051a15051baa0b89286a8b5b1a5a19491838673b863b563b263b3729362863276326532b132 box12112_30_gram232_run0_eq (box12112_30_gram232_run32_eq)

def box12112_30_gram232 : Tree 12 := .close 37 0xa0525032a2b1a05153215021a15051baa0b8b1a5a1949183b563b3729362b132b0329271a051a15051baa0b89286a8b5b1a5a19491838673b863b563b263b3729362863276326532b132
private theorem box12112_30_gram232_checked : box12112_30_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram232_run (by decide +kernel)

private def box12112_30_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram231_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a15051baa0b89286a8b5b1a5a19491838673b863b563b263b063b3729362506276326532b1326032a150))).map Grid.toRows)
private def box12112_30_gram233_run0 : Option (Grid 12) := box12112_30_gram233_run0Rows.map Grid.ofRows
private theorem box12112_30_gram233_run0_eq : (box12112_30_gram231_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a15051baa0b89286a8b5b1a5a19491838673b863b563b263b063b3729362506276326532b1326032a150)) = box12112_30_gram233_run0 := by decide +kernel

private theorem box12112_30_gram233_run : box12112_30_gram231_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a15051baa0b89286a8b5b1a5a19491838673b863b563b263b063b3729362506276326532b1326032a150) = box12112_30_gram233_run0 :=
  box12112_30_gram233_run0_eq

def box12112_30_gram233 : Tree 12 := .close 30 0x51bab1a5a1949183b563b3729362b1329271a15051baa0b89286a8b5b1a5a19491838673b863b563b263b063b3729362506276326532b1326032a150
private theorem box12112_30_gram233_checked : box12112_30_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram233_run (by decide +kernel)

def box12112_30_gram231 : Tree 12 := .split 58 0xa0b8a8b5b832b032a051a150a0b8a8b5b563b263b372b832b032b263b372a051a0b7a1949183b263b37293629271a721a1949183b263b063b372b263b37293629271b263b163b372b263b372b263b372713270329286b27672839183936250628652863276326532813251328032603292712130 3 6 (-7520441791939) box12112_30_gram232 box12112_30_gram233
private theorem box12112_30_gram231_checked : box12112_30_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram231_run box12112_30_gram231_left_eq box12112_30_gram231_right_eq box12112_30_gram232_checked box12112_30_gram233_checked

def box12112_30_gram229 : Tree 12 := .split 3 0x728350828652 2 3 (35853926302227) box12112_30_gram230 box12112_30_gram231
private theorem box12112_30_gram229_checked : box12112_30_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram229_run box12112_30_gram229_left_eq box12112_30_gram229_right_eq box12112_30_gram230_checked box12112_30_gram231_checked

def box12112_30_gram219 : Tree 12 := .split 1 0x6532 2 8 (-153377337276482) box12112_30_gram220 box12112_30_gram229
theorem box12112_30_gram219_checked : box12112_30_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram219_run box12112_30_gram219_left_eq box12112_30_gram219_right_eq box12112_30_gram220_checked box12112_30_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

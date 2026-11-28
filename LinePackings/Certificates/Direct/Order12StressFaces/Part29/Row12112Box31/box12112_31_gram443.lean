module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram417_right.bind (run row12112Orientation.signs 3 0x653261326130))).map Grid.toRows)
private def box12112_31_gram443_run0 : Option (Grid 12) := box12112_31_gram443_run0Rows.map Grid.ofRows
private theorem box12112_31_gram443_run0_eq : (box12112_31_gram417_right.bind (run row12112Orientation.signs 3 0x653261326130)) = box12112_31_gram443_run0 := by decide +kernel

private theorem box12112_31_gram443_run : box12112_31_gram417_right.bind (run row12112Orientation.signs 3 0x653261326130) = box12112_31_gram443_run0 :=
  box12112_31_gram443_run0_eq

private def box12112_31_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram443_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram443_left : Option (Grid 12) := box12112_31_gram443_leftRows.map Grid.ofRows
private theorem box12112_31_gram443_left_eq : splitChild? row12112Orientation.signs box12112_31_gram443_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram443_left := by decide +kernel

private def box12112_31_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram443_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram443_right : Option (Grid 12) := box12112_31_gram443_rightRows.map Grid.ofRows
private theorem box12112_31_gram443_right_eq : splitChild? row12112Orientation.signs box12112_31_gram443_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram443_right := by decide +kernel

private theorem box12112_31_gram444_run : box12112_31_gram443_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram443_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram443_left

private def box12112_31_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram443_left 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram444_left : Option (Grid 12) := box12112_31_gram444_leftRows.map Grid.ofRows
private theorem box12112_31_gram444_left_eq : splitChild? row12112Orientation.signs box12112_31_gram443_left 0 0 2 3 (46133835949478) false = box12112_31_gram444_left := by decide +kernel

private def box12112_31_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram443_left 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram444_right : Option (Grid 12) := box12112_31_gram444_rightRows.map Grid.ofRows
private theorem box12112_31_gram444_right_eq : splitChild? row12112Orientation.signs box12112_31_gram443_left 0 0 2 3 (46133835949478) true = box12112_31_gram444_right := by decide +kernel

private def box12112_31_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram444_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3729283b263b372936243819286b276b16576838632813272838163516351628652653261322130))).map Grid.toRows)
private def box12112_31_gram445_run0 : Option (Grid 12) := box12112_31_gram445_run0Rows.map Grid.ofRows
private theorem box12112_31_gram445_run0_eq : (box12112_31_gram444_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3729283b263b372936243819286b276b16576838632813272838163516351628652653261322130)) = box12112_31_gram445_run0 := by decide +kernel

private theorem box12112_31_gram445_run : box12112_31_gram444_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b3729283b263b372936243819286b276b16576838632813272838163516351628652653261322130) = box12112_31_gram445_run0 :=
  box12112_31_gram445_run0_eq

private def box12112_31_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram445_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram445_left : Option (Grid 12) := box12112_31_gram445_leftRows.map Grid.ofRows
private theorem box12112_31_gram445_left_eq : splitChild? row12112Orientation.signs box12112_31_gram445_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram445_left := by decide +kernel

private def box12112_31_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram445_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram445_right : Option (Grid 12) := box12112_31_gram445_rightRows.map Grid.ofRows
private theorem box12112_31_gram445_right_eq : splitChild? row12112Orientation.signs box12112_31_gram445_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram445_right := by decide +kernel

private def box12112_31_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram445_left.bind (run row12112Orientation.signs 13 0x4310b263b37240314310b263b372b263b372b263613260324031))).map Grid.toRows)
private def box12112_31_gram446_run0 : Option (Grid 12) := box12112_31_gram446_run0Rows.map Grid.ofRows
private theorem box12112_31_gram446_run0_eq : (box12112_31_gram445_left.bind (run row12112Orientation.signs 13 0x4310b263b37240314310b263b372b263b372b263613260324031)) = box12112_31_gram446_run0 := by decide +kernel

private theorem box12112_31_gram446_run : box12112_31_gram445_left.bind (run row12112Orientation.signs 13 0x4310b263b37240314310b263b372b263b372b263613260324031) = box12112_31_gram446_run0 :=
  box12112_31_gram446_run0_eq

private def box12112_31_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram446_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram446_left : Option (Grid 12) := box12112_31_gram446_leftRows.map Grid.ofRows
private theorem box12112_31_gram446_left_eq : splitChild? row12112Orientation.signs box12112_31_gram446_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram446_left := by decide +kernel

private def box12112_31_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram446_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram446_right : Option (Grid 12) := box12112_31_gram446_rightRows.map Grid.ofRows
private theorem box12112_31_gram446_right_eq : splitChild? row12112Orientation.signs box12112_31_gram446_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram446_right := by decide +kernel

private def box12112_31_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram446_left.bind (run row12112Orientation.signs 12 0x845340314310403143104031431040314381728353828132))).map Grid.toRows)
private def box12112_31_gram447_run0 : Option (Grid 12) := box12112_31_gram447_run0Rows.map Grid.ofRows
private theorem box12112_31_gram447_run0_eq : (box12112_31_gram446_left.bind (run row12112Orientation.signs 12 0x845340314310403143104031431040314381728353828132)) = box12112_31_gram447_run0 := by decide +kernel

private theorem box12112_31_gram447_run : box12112_31_gram446_left.bind (run row12112Orientation.signs 12 0x845340314310403143104031431040314381728353828132) = box12112_31_gram447_run0 :=
  box12112_31_gram447_run0_eq

private def box12112_31_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram447_run0 0 0 2 3 (38279970038734) false).map Grid.toRows)
private def box12112_31_gram447_left : Option (Grid 12) := box12112_31_gram447_leftRows.map Grid.ofRows
private theorem box12112_31_gram447_left_eq : splitChild? row12112Orientation.signs box12112_31_gram447_run0 0 0 2 3 (38279970038734) false = box12112_31_gram447_left := by decide +kernel

private def box12112_31_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram447_run0 0 0 2 3 (38279970038734) true).map Grid.toRows)
private def box12112_31_gram447_right : Option (Grid 12) := box12112_31_gram447_rightRows.map Grid.ofRows
private theorem box12112_31_gram447_right_eq : splitChild? row12112Orientation.signs box12112_31_gram447_run0 0 0 2 3 (38279970038734) true = box12112_31_gram447_right := by decide +kernel

private def box12112_31_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram447_left.bind (run row12112Orientation.signs 23 0x51baa1b8b832b532b132b387a187a8b5a7b5b873b563b263b372b8327532653251327283b2635382b37281322130))).map Grid.toRows)
private def box12112_31_gram448_run0 : Option (Grid 12) := box12112_31_gram448_run0Rows.map Grid.ofRows
private theorem box12112_31_gram448_run0_eq : (box12112_31_gram447_left.bind (run row12112Orientation.signs 23 0x51baa1b8b832b532b132b387a187a8b5a7b5b873b563b263b372b8327532653251327283b2635382b37281322130)) = box12112_31_gram448_run0 := by decide +kernel

private theorem box12112_31_gram448_run : box12112_31_gram447_left.bind (run row12112Orientation.signs 23 0x51baa1b8b832b532b132b387a187a8b5a7b5b873b563b263b372b8327532653251327283b2635382b37281322130) = box12112_31_gram448_run0 :=
  box12112_31_gram448_run0_eq

def box12112_31_gram448 : Tree 12 := .close 23 0x51baa1b8b832b532b132b387a187a8b5a7b5b873b563b263b372b8327532653251327283b2635382b37281322130
private theorem box12112_31_gram448_checked : box12112_31_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram448_run (by decide +kernel)

private def box12112_31_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram447_right.bind (run row12112Orientation.signs 15 0x864184314321648042969286928380738632813261327032603264802130))).map Grid.toRows)
private def box12112_31_gram449_run0 : Option (Grid 12) := box12112_31_gram449_run0Rows.map Grid.ofRows
private theorem box12112_31_gram449_run0_eq : (box12112_31_gram447_right.bind (run row12112Orientation.signs 15 0x864184314321648042969286928380738632813261327032603264802130)) = box12112_31_gram449_run0 := by decide +kernel

private theorem box12112_31_gram449_run : box12112_31_gram447_right.bind (run row12112Orientation.signs 15 0x864184314321648042969286928380738632813261327032603264802130) = box12112_31_gram449_run0 :=
  box12112_31_gram449_run0_eq

def box12112_31_gram449 : Tree 12 := .close 15 0x864184314321648042969286928380738632813261327032603264802130
private theorem box12112_31_gram449_checked : box12112_31_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram449_run (by decide +kernel)

def box12112_31_gram447 : Tree 12 := .split 12 0x845340314310403143104031431040314381728353828132 2 3 (38279970038734) box12112_31_gram448 box12112_31_gram449
private theorem box12112_31_gram447_checked : box12112_31_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram447_run box12112_31_gram447_left_eq box12112_31_gram447_right_eq box12112_31_gram448_checked box12112_31_gram449_checked

private def box12112_31_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram446_right.bind (run row12112Orientation.signs 32 0x43b2b342b432428184314321b3874296928686b3b873b263b8326481843164804310b387b873b863b2634031b387b873b8634381b3879283b87384535382b372b83286328132))).map Grid.toRows)
private def box12112_31_gram450_run0 : Option (Grid 12) := box12112_31_gram450_run0Rows.map Grid.ofRows
private theorem box12112_31_gram450_run0_eq : (box12112_31_gram446_right.bind (run row12112Orientation.signs 32 0x43b2b342b432428184314321b3874296928686b3b873b263b8326481843164804310b387b873b863b2634031b387b873b8634381b3879283b87384535382b372b83286328132)) = box12112_31_gram450_run0 := by decide +kernel

private def box12112_31_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram450_run0.bind (run row12112Orientation.signs 3 0x43b2b342b432))).map Grid.toRows)
private def box12112_31_gram450_run32 : Option (Grid 12) := box12112_31_gram450_run32Rows.map Grid.ofRows
private theorem box12112_31_gram450_run32_eq : (box12112_31_gram450_run0.bind (run row12112Orientation.signs 3 0x43b2b342b432)) = box12112_31_gram450_run32 := by decide +kernel

private theorem box12112_31_gram450_run : box12112_31_gram446_right.bind (run row12112Orientation.signs 35 0x43b2b342b432428184314321b3874296928686b3b873b263b8326481843164804310b387b873b863b2634031b387b873b8634381b3879283b87384535382b372b83286328132) = box12112_31_gram450_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x43b2b342b432428184314321b3874296928686b3b873b263b8326481843164804310b387b873b863b2634031b387b873b8634381b3879283b87384535382b372b83286328132 box12112_31_gram450_run0_eq (box12112_31_gram450_run32_eq)

def box12112_31_gram450 : Tree 12 := .close 35 0x43b2b342b432428184314321b3874296928686b3b873b263b8326481843164804310b387b873b863b2634031b387b873b8634381b3879283b87384535382b372b83286328132
private theorem box12112_31_gram450_checked : box12112_31_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram450_run (by decide +kernel)

def box12112_31_gram446 : Tree 12 := .split 13 0x4310b263b37240314310b263b372b263b372b263613260324031 2 8 (-108857933793625) box12112_31_gram447 box12112_31_gram450
private theorem box12112_31_gram446_checked : box12112_31_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram446_run box12112_31_gram446_left_eq box12112_31_gram446_right_eq box12112_31_gram447_checked box12112_31_gram450_checked

private def box12112_31_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram445_right.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673b263b832653240314310b387538676b3b873b263b832653240314310b387b873b863b26340314310b387b873b86340314310b387b873b863b372863261324031))).map Grid.toRows)
private def box12112_31_gram451_run0 : Option (Grid 12) := box12112_31_gram451_run0Rows.map Grid.ofRows
private theorem box12112_31_gram451_run0_eq : (box12112_31_gram445_right.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673b263b832653240314310b387538676b3b873b263b832653240314310b387b873b863b26340314310b387b873b86340314310b387b873b863b372863261324031)) = box12112_31_gram451_run0 := by decide +kernel

private def box12112_31_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_run0.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673))).map Grid.toRows)
private def box12112_31_gram451_run32 : Option (Grid 12) := box12112_31_gram451_run32Rows.map Grid.ofRows
private theorem box12112_31_gram451_run32_eq : (box12112_31_gram451_run0.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673)) = box12112_31_gram451_run32 := by decide +kernel

private def box12112_31_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_run32.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b43251324251))).map Grid.toRows)
private def box12112_31_gram451_run64 : Option (Grid 12) := box12112_31_gram451_run64Rows.map Grid.ofRows
private theorem box12112_31_gram451_run64_eq : (box12112_31_gram451_run32.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b43251324251)) = box12112_31_gram451_run64 := by decide +kernel

private def box12112_31_gram451_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_run64.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b453))).map Grid.toRows)
private def box12112_31_gram451_run96 : Option (Grid 12) := box12112_31_gram451_run96Rows.map Grid.ofRows
private theorem box12112_31_gram451_run96_eq : (box12112_31_gram451_run64.bind (run row12112Orientation.signs 32 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b453)) = box12112_31_gram451_run96 := by decide +kernel

private def box12112_31_gram451_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_run96.bind (run row12112Orientation.signs 15 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532))).map Grid.toRows)
private def box12112_31_gram451_run128 : Option (Grid 12) := box12112_31_gram451_run128Rows.map Grid.ofRows
private theorem box12112_31_gram451_run128_eq : (box12112_31_gram451_run96.bind (run row12112Orientation.signs 15 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532)) = box12112_31_gram451_run128 := by decide +kernel

private theorem box12112_31_gram451_run : box12112_31_gram445_right.bind (run row12112Orientation.signs 143 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673b263b832653240314310b387538676b3b873b263b832653240314310b387b873b863b26340314310b387b873b86340314310b387b873b863b372863261324031) = box12112_31_gram451_run128 :=
  run_from_eq row12112Orientation.signs 32 111 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673b263b832653240314310b387538676b3b873b263b832653240314310b387b873b863b26340314310b387b873b86340314310b387b873b863b372863261324031 box12112_31_gram451_run0_eq (run_from_eq row12112Orientation.signs 32 79 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673 box12112_31_gram451_run32_eq (run_from_eq row12112Orientation.signs 32 47 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b43251324251 box12112_31_gram451_run64_eq (run_from_eq row12112Orientation.signs 32 15 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b453 box12112_31_gram451_run96_eq (box12112_31_gram451_run128_eq))))

private def box12112_31_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram451_run128 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram451_left : Option (Grid 12) := box12112_31_gram451_leftRows.map Grid.ofRows
private theorem box12112_31_gram451_left_eq : splitChild? row12112Orientation.signs box12112_31_gram451_run128 0 0 2 8 (-108857933793625) false = box12112_31_gram451_left := by decide +kernel

private def box12112_31_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram451_run128 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram451_right : Option (Grid 12) := box12112_31_gram451_rightRows.map Grid.ofRows
private theorem box12112_31_gram451_right_eq : splitChild? row12112Orientation.signs box12112_31_gram451_run128 0 0 2 8 (-108857933793625) true = box12112_31_gram451_right := by decide +kernel

private def box12112_31_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_left.bind (run row12112Orientation.signs 1 0x5321))).map Grid.toRows)
private def box12112_31_gram452_run0 : Option (Grid 12) := box12112_31_gram452_run0Rows.map Grid.ofRows
private theorem box12112_31_gram452_run0_eq : (box12112_31_gram451_left.bind (run row12112Orientation.signs 1 0x5321)) = box12112_31_gram452_run0 := by decide +kernel

private theorem box12112_31_gram452_run : box12112_31_gram451_left.bind (run row12112Orientation.signs 1 0x5321) = box12112_31_gram452_run0 :=
  box12112_31_gram452_run0_eq

def box12112_31_gram452 : Tree 12 := .close 1 0x5321
private theorem box12112_31_gram452_checked : box12112_31_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram452_run (by decide +kernel)

private def box12112_31_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram451_right.bind (run row12112Orientation.signs 1 0x5321))).map Grid.toRows)
private def box12112_31_gram453_run0 : Option (Grid 12) := box12112_31_gram453_run0Rows.map Grid.ofRows
private theorem box12112_31_gram453_run0_eq : (box12112_31_gram451_right.bind (run row12112Orientation.signs 1 0x5321)) = box12112_31_gram453_run0 := by decide +kernel

private theorem box12112_31_gram453_run : box12112_31_gram451_right.bind (run row12112Orientation.signs 1 0x5321) = box12112_31_gram453_run0 :=
  box12112_31_gram453_run0_eq

def box12112_31_gram453 : Tree 12 := .close 1 0x5321
private theorem box12112_31_gram453_checked : box12112_31_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram453_run (by decide +kernel)

def box12112_31_gram451 : Tree 12 := .split 143 0x51ba21b75386b1a486b3b873b463b2637263a163a653645343b2b5326532b432b132a132a3414231431054bab38742965386a6b386b376b3a2b3b873b263b453645343b2a182b832b532b4324231403154baa3b8b3875386a8b5a3b5b45343b2b832b5326532425154bab3875386b8738673b263b5326532b4325132425154baa3b7b3875386a28576b3a2b3b8738673b563b263b8326532b4325132425154baa7b8a3b7b3875386a8b576b3b8738673b563b2635163b8326532b4325132a3b84298b387538676b3b8738673b263b83265324310b387538676b3b8738673b263b832653240314310b387538676b3b873b263b832653240314310b387b873b863b26340314310b387b873b86340314310b387b873b863b372863261324031 2 8 (-108857933793625) box12112_31_gram452 box12112_31_gram453
private theorem box12112_31_gram451_checked : box12112_31_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram451_run box12112_31_gram451_left_eq box12112_31_gram451_right_eq box12112_31_gram452_checked box12112_31_gram453_checked

def box12112_31_gram445 : Tree 12 := .split 25 0xb263b372b263b372b263b3729283b263b372936243819286b276b16576838632813272838163516351628652653261322130 3 6 (-36345323343147) box12112_31_gram446 box12112_31_gram451
private theorem box12112_31_gram445_checked : box12112_31_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram445_run box12112_31_gram445_left_eq box12112_31_gram445_right_eq box12112_31_gram446_checked box12112_31_gram451_checked

private def box12112_31_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram444_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130))).map Grid.toRows)
private def box12112_31_gram454_run0 : Option (Grid 12) := box12112_31_gram454_run0Rows.map Grid.ofRows
private theorem box12112_31_gram454_run0_eq : (box12112_31_gram444_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130)) = box12112_31_gram454_run0 := by decide +kernel

private theorem box12112_31_gram454_run : box12112_31_gram444_right.bind (run row12112Orientation.signs 8 0x86528152653251325382516261322130) = box12112_31_gram454_run0 :=
  box12112_31_gram454_run0_eq

private def box12112_31_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram454_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram454_left : Option (Grid 12) := box12112_31_gram454_leftRows.map Grid.ofRows
private theorem box12112_31_gram454_left_eq : splitChild? row12112Orientation.signs box12112_31_gram454_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram454_left := by decide +kernel

private def box12112_31_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram454_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram454_right : Option (Grid 12) := box12112_31_gram454_rightRows.map Grid.ofRows
private theorem box12112_31_gram454_right_eq : splitChild? row12112Orientation.signs box12112_31_gram454_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram454_right := by decide +kernel

private def box12112_31_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram454_left.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_31_gram455_run0 : Option (Grid 12) := box12112_31_gram455_run0Rows.map Grid.ofRows
private theorem box12112_31_gram455_run0_eq : (box12112_31_gram454_left.bind (run row12112Orientation.signs 1 0xb165)) = box12112_31_gram455_run0 := by decide +kernel

private theorem box12112_31_gram455_run : box12112_31_gram454_left.bind (run row12112Orientation.signs 1 0xb165) = box12112_31_gram455_run0 :=
  box12112_31_gram455_run0_eq

private def box12112_31_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram455_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram455_left : Option (Grid 12) := box12112_31_gram455_leftRows.map Grid.ofRows
private theorem box12112_31_gram455_left_eq : splitChild? row12112Orientation.signs box12112_31_gram455_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram455_left := by decide +kernel

private def box12112_31_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram455_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram455_right : Option (Grid 12) := box12112_31_gram455_rightRows.map Grid.ofRows
private theorem box12112_31_gram455_right_eq : splitChild? row12112Orientation.signs box12112_31_gram455_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram455_right := by decide +kernel

private def box12112_31_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632))).map Grid.toRows)
private def box12112_31_gram456_run0 : Option (Grid 12) := box12112_31_gram456_run0Rows.map Grid.ofRows
private theorem box12112_31_gram456_run0_eq : (box12112_31_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632)) = box12112_31_gram456_run0 := by decide +kernel

private theorem box12112_31_gram456_run : box12112_31_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632) = box12112_31_gram456_run0 :=
  box12112_31_gram456_run0_eq

private def box12112_31_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram456_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram456_left : Option (Grid 12) := box12112_31_gram456_leftRows.map Grid.ofRows
private theorem box12112_31_gram456_left_eq : splitChild? row12112Orientation.signs box12112_31_gram456_run0 0 0 2 3 (53987701860222) false = box12112_31_gram456_left := by decide +kernel

private def box12112_31_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram456_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram456_right : Option (Grid 12) := box12112_31_gram456_rightRows.map Grid.ofRows
private theorem box12112_31_gram456_right_eq : splitChild? row12112Orientation.signs box12112_31_gram456_run0 0 0 2 3 (53987701860222) true = box12112_31_gram456_right := by decide +kernel

private def box12112_31_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram456_left.bind (run row12112Orientation.signs 29 0x61b7b1a5a194b563a9829182b372b172653271325132a2519286a194768392837283b263538291825182b3729362863281326132513292712130))).map Grid.toRows)
private def box12112_31_gram457_run0 : Option (Grid 12) := box12112_31_gram457_run0Rows.map Grid.ofRows
private theorem box12112_31_gram457_run0_eq : (box12112_31_gram456_left.bind (run row12112Orientation.signs 29 0x61b7b1a5a194b563a9829182b372b172653271325132a2519286a194768392837283b263538291825182b3729362863281326132513292712130)) = box12112_31_gram457_run0 := by decide +kernel

private theorem box12112_31_gram457_run : box12112_31_gram456_left.bind (run row12112Orientation.signs 29 0x61b7b1a5a194b563a9829182b372b172653271325132a2519286a194768392837283b263538291825182b3729362863281326132513292712130) = box12112_31_gram457_run0 :=
  box12112_31_gram457_run0_eq

def box12112_31_gram457 : Tree 12 := .close 29 0x61b7b1a5a194b563a9829182b372b172653271325132a2519286a194768392837283b263538291825182b3729362863281326132513292712130
private theorem box12112_31_gram457_checked : box12112_31_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram457_run (by decide +kernel)

private def box12112_31_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram456_right.bind (run row12112Orientation.signs 21 0x618486928491649164819271648091827132803284919286918672838063918286328132613260322130))).map Grid.toRows)
private def box12112_31_gram458_run0 : Option (Grid 12) := box12112_31_gram458_run0Rows.map Grid.ofRows
private theorem box12112_31_gram458_run0_eq : (box12112_31_gram456_right.bind (run row12112Orientation.signs 21 0x618486928491649164819271648091827132803284919286918672838063918286328132613260322130)) = box12112_31_gram458_run0 := by decide +kernel

private theorem box12112_31_gram458_run : box12112_31_gram456_right.bind (run row12112Orientation.signs 21 0x618486928491649164819271648091827132803284919286918672838063918286328132613260322130) = box12112_31_gram458_run0 :=
  box12112_31_gram458_run0_eq

def box12112_31_gram458 : Tree 12 := .close 21 0x618486928491649164819271648091827132803284919286918672838063918286328132613260322130
private theorem box12112_31_gram458_checked : box12112_31_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram458_run (by decide +kernel)

def box12112_31_gram456 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632 2 3 (53987701860222) box12112_31_gram457 box12112_31_gram458
private theorem box12112_31_gram456_checked : box12112_31_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram456_run box12112_31_gram456_left_eq box12112_31_gram456_right_eq box12112_31_gram457_checked box12112_31_gram458_checked

private theorem box12112_31_gram459_run : box12112_31_gram455_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram455_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram455_right

private def box12112_31_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram455_right 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram459_left : Option (Grid 12) := box12112_31_gram459_leftRows.map Grid.ofRows
private theorem box12112_31_gram459_left_eq : splitChild? row12112Orientation.signs box12112_31_gram455_right 0 0 2 3 (53987701860222) false = box12112_31_gram459_left := by decide +kernel

private def box12112_31_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram455_right 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram459_right : Option (Grid 12) := box12112_31_gram459_rightRows.map Grid.ofRows
private theorem box12112_31_gram459_right_eq : splitChild? row12112Orientation.signs box12112_31_gram455_right 0 0 2 3 (53987701860222) true = box12112_31_gram459_right := by decide +kernel

private def box12112_31_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram459_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_31_gram460_run0 : Option (Grid 12) := box12112_31_gram460_run0Rows.map Grid.ofRows
private theorem box12112_31_gram460_run0_eq : (box12112_31_gram459_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_31_gram460_run0 := by decide +kernel

private theorem box12112_31_gram460_run : box12112_31_gram459_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_31_gram460_run0 :=
  box12112_31_gram460_run0_eq

def box12112_31_gram460 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_31_gram460_checked : box12112_31_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram460_run (by decide +kernel)

private def box12112_31_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram459_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_31_gram461_run0 : Option (Grid 12) := box12112_31_gram461_run0Rows.map Grid.ofRows
private theorem box12112_31_gram461_run0_eq : (box12112_31_gram459_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_31_gram461_run0 := by decide +kernel

private theorem box12112_31_gram461_run : box12112_31_gram459_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_31_gram461_run0 :=
  box12112_31_gram461_run0_eq

def box12112_31_gram461 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_31_gram461_checked : box12112_31_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram461_run (by decide +kernel)

def box12112_31_gram459 : Tree 12 := .split 0 0x0 2 3 (53987701860222) box12112_31_gram460 box12112_31_gram461
private theorem box12112_31_gram459_checked : box12112_31_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram459_run box12112_31_gram459_left_eq box12112_31_gram459_right_eq box12112_31_gram460_checked box12112_31_gram461_checked

def box12112_31_gram455 : Tree 12 := .split 1 0xb165 2 8 (-108857933793625) box12112_31_gram456 box12112_31_gram459
private theorem box12112_31_gram455_checked : box12112_31_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram455_run box12112_31_gram455_left_eq box12112_31_gram455_right_eq box12112_31_gram456_checked box12112_31_gram459_checked

private def box12112_31_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram454_right.bind (run row12112Orientation.signs 4 0xb376b16576838632))).map Grid.toRows)
private def box12112_31_gram462_run0 : Option (Grid 12) := box12112_31_gram462_run0Rows.map Grid.ofRows
private theorem box12112_31_gram462_run0_eq : (box12112_31_gram454_right.bind (run row12112Orientation.signs 4 0xb376b16576838632)) = box12112_31_gram462_run0 := by decide +kernel

private theorem box12112_31_gram462_run : box12112_31_gram454_right.bind (run row12112Orientation.signs 4 0xb376b16576838632) = box12112_31_gram462_run0 :=
  box12112_31_gram462_run0_eq

private def box12112_31_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram462_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram462_left : Option (Grid 12) := box12112_31_gram462_leftRows.map Grid.ofRows
private theorem box12112_31_gram462_left_eq : splitChild? row12112Orientation.signs box12112_31_gram462_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram462_left := by decide +kernel

private def box12112_31_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram462_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram462_right : Option (Grid 12) := box12112_31_gram462_rightRows.map Grid.ofRows
private theorem box12112_31_gram462_right_eq : splitChild? row12112Orientation.signs box12112_31_gram462_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram462_right := by decide +kernel

private def box12112_31_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram462_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632))).map Grid.toRows)
private def box12112_31_gram463_run0 : Option (Grid 12) := box12112_31_gram463_run0Rows.map Grid.ofRows
private theorem box12112_31_gram463_run0_eq : (box12112_31_gram462_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632)) = box12112_31_gram463_run0 := by decide +kernel

private theorem box12112_31_gram463_run : box12112_31_gram462_left.bind (run row12112Orientation.signs 8 0xb263b372b263b37292867283b2638632) = box12112_31_gram463_run0 :=
  box12112_31_gram463_run0_eq

private def box12112_31_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram463_run0 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram463_left : Option (Grid 12) := box12112_31_gram463_leftRows.map Grid.ofRows
private theorem box12112_31_gram463_left_eq : splitChild? row12112Orientation.signs box12112_31_gram463_run0 0 0 2 3 (53987701860222) false = box12112_31_gram463_left := by decide +kernel

private def box12112_31_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram463_run0 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram463_right : Option (Grid 12) := box12112_31_gram463_rightRows.map Grid.ofRows
private theorem box12112_31_gram463_right_eq : splitChild? row12112Orientation.signs box12112_31_gram463_run0 0 0 2 3 (53987701860222) true = box12112_31_gram463_right := by decide +kernel

private def box12112_31_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram463_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_31_gram464_run0 : Option (Grid 12) := box12112_31_gram464_run0Rows.map Grid.ofRows
private theorem box12112_31_gram464_run0_eq : (box12112_31_gram463_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_31_gram464_run0 := by decide +kernel

private theorem box12112_31_gram464_run : box12112_31_gram463_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_31_gram464_run0 :=
  box12112_31_gram464_run0_eq

def box12112_31_gram464 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_31_gram464_checked : box12112_31_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram464_run (by decide +kernel)

private def box12112_31_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram463_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b3726532713251329271a2519286a1947283b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_31_gram465_run0 : Option (Grid 12) := box12112_31_gram465_run0Rows.map Grid.ofRows
private theorem box12112_31_gram465_run0_eq : (box12112_31_gram463_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b3726532713251329271a2519286a1947283b263538291825182b3728632813251322130)) = box12112_31_gram465_run0 := by decide +kernel

private theorem box12112_31_gram465_run : box12112_31_gram463_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b3726532713251329271a2519286a1947283b263538291825182b3728632813251322130) = box12112_31_gram465_run0 :=
  box12112_31_gram465_run0_eq

def box12112_31_gram465 : Tree 12 := .close 25 0x21b7b1a5a194b563b263a9829182b3726532713251329271a2519286a1947283b263538291825182b3728632813251322130
private theorem box12112_31_gram465_checked : box12112_31_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram465_run (by decide +kernel)

def box12112_31_gram463 : Tree 12 := .split 8 0xb263b372b263b37292867283b2638632 2 3 (53987701860222) box12112_31_gram464 box12112_31_gram465
private theorem box12112_31_gram463_checked : box12112_31_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram463_run box12112_31_gram463_left_eq box12112_31_gram463_right_eq box12112_31_gram464_checked box12112_31_gram465_checked

private theorem box12112_31_gram466_run : box12112_31_gram462_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram462_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram462_right

private def box12112_31_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram462_right 0 0 2 3 (53987701860222) false).map Grid.toRows)
private def box12112_31_gram466_left : Option (Grid 12) := box12112_31_gram466_leftRows.map Grid.ofRows
private theorem box12112_31_gram466_left_eq : splitChild? row12112Orientation.signs box12112_31_gram462_right 0 0 2 3 (53987701860222) false = box12112_31_gram466_left := by decide +kernel

private def box12112_31_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram462_right 0 0 2 3 (53987701860222) true).map Grid.toRows)
private def box12112_31_gram466_right : Option (Grid 12) := box12112_31_gram466_rightRows.map Grid.ofRows
private theorem box12112_31_gram466_right_eq : splitChild? row12112Orientation.signs box12112_31_gram462_right 0 0 2 3 (53987701860222) true = box12112_31_gram466_right := by decide +kernel

private def box12112_31_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram466_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130))).map Grid.toRows)
private def box12112_31_gram467_run0 : Option (Grid 12) := box12112_31_gram467_run0Rows.map Grid.ofRows
private theorem box12112_31_gram467_run0_eq : (box12112_31_gram466_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130)) = box12112_31_gram467_run0 := by decide +kernel

private theorem box12112_31_gram467_run : box12112_31_gram466_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130) = box12112_31_gram467_run0 :=
  box12112_31_gram467_run0_eq

def box12112_31_gram467 : Tree 12 := .close 12 0x619491846483845343818461538291828632813261322130
private theorem box12112_31_gram467_checked : box12112_31_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram467_run (by decide +kernel)

private def box12112_31_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram466_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_31_gram468_run0 : Option (Grid 12) := box12112_31_gram468_run0Rows.map Grid.ofRows
private theorem box12112_31_gram468_run0_eq : (box12112_31_gram466_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_31_gram468_run0 := by decide +kernel

private theorem box12112_31_gram468_run : box12112_31_gram466_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_31_gram468_run0 :=
  box12112_31_gram468_run0_eq

def box12112_31_gram468 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_31_gram468_checked : box12112_31_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram468_run (by decide +kernel)

def box12112_31_gram466 : Tree 12 := .split 0 0x0 2 3 (53987701860222) box12112_31_gram467 box12112_31_gram468
private theorem box12112_31_gram466_checked : box12112_31_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram466_run box12112_31_gram466_left_eq box12112_31_gram466_right_eq box12112_31_gram467_checked box12112_31_gram468_checked

def box12112_31_gram462 : Tree 12 := .split 4 0xb376b16576838632 2 8 (-108857933793625) box12112_31_gram463 box12112_31_gram466
private theorem box12112_31_gram462_checked : box12112_31_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram462_run box12112_31_gram462_left_eq box12112_31_gram462_right_eq box12112_31_gram463_checked box12112_31_gram466_checked

def box12112_31_gram454 : Tree 12 := .split 8 0x86528152653251325382516261322130 3 6 (-36345323343147) box12112_31_gram455 box12112_31_gram462
private theorem box12112_31_gram454_checked : box12112_31_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram454_run box12112_31_gram454_left_eq box12112_31_gram454_right_eq box12112_31_gram455_checked box12112_31_gram462_checked

def box12112_31_gram444 : Tree 12 := .split 0 0x0 2 3 (46133835949478) box12112_31_gram445 box12112_31_gram454
private theorem box12112_31_gram444_checked : box12112_31_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram444_run box12112_31_gram444_left_eq box12112_31_gram444_right_eq box12112_31_gram445_checked box12112_31_gram454_checked

private def box12112_31_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram443_right.bind (run row12112Orientation.signs 4 0x8163863242858652))).map Grid.toRows)
private def box12112_31_gram469_run0 : Option (Grid 12) := box12112_31_gram469_run0Rows.map Grid.ofRows
private theorem box12112_31_gram469_run0_eq : (box12112_31_gram443_right.bind (run row12112Orientation.signs 4 0x8163863242858652)) = box12112_31_gram469_run0 := by decide +kernel

private theorem box12112_31_gram469_run : box12112_31_gram443_right.bind (run row12112Orientation.signs 4 0x8163863242858652) = box12112_31_gram469_run0 :=
  box12112_31_gram469_run0_eq

private def box12112_31_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram469_run0 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram469_left : Option (Grid 12) := box12112_31_gram469_leftRows.map Grid.ofRows
private theorem box12112_31_gram469_left_eq : splitChild? row12112Orientation.signs box12112_31_gram469_run0 0 0 2 3 (46133835949478) false = box12112_31_gram469_left := by decide +kernel

private def box12112_31_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram469_run0 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram469_right : Option (Grid 12) := box12112_31_gram469_rightRows.map Grid.ofRows
private theorem box12112_31_gram469_right_eq : splitChild? row12112Orientation.signs box12112_31_gram469_run0 0 0 2 3 (46133835949478) true = box12112_31_gram469_right := by decide +kernel

private def box12112_31_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram469_left.bind (run row12112Orientation.signs 32 0xb342b432428184314321213032b7b3874296b873b263b8326481843164804310b387b873b863b2634031b387b873b863b37243819286b276768372838632813261322130))).map Grid.toRows)
private def box12112_31_gram470_run0 : Option (Grid 12) := box12112_31_gram470_run0Rows.map Grid.ofRows
private theorem box12112_31_gram470_run0_eq : (box12112_31_gram469_left.bind (run row12112Orientation.signs 32 0xb342b432428184314321213032b7b3874296b873b263b8326481843164804310b387b873b863b2634031b387b873b863b37243819286b276768372838632813261322130)) = box12112_31_gram470_run0 := by decide +kernel

private def box12112_31_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram470_run0.bind (run row12112Orientation.signs 2 0xb342b432))).map Grid.toRows)
private def box12112_31_gram470_run32 : Option (Grid 12) := box12112_31_gram470_run32Rows.map Grid.ofRows
private theorem box12112_31_gram470_run32_eq : (box12112_31_gram470_run0.bind (run row12112Orientation.signs 2 0xb342b432)) = box12112_31_gram470_run32 := by decide +kernel

private theorem box12112_31_gram470_run : box12112_31_gram469_left.bind (run row12112Orientation.signs 34 0xb342b432428184314321213032b7b3874296b873b263b8326481843164804310b387b873b863b2634031b387b873b863b37243819286b276768372838632813261322130) = box12112_31_gram470_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb342b432428184314321213032b7b3874296b873b263b8326481843164804310b387b873b863b2634031b387b873b863b37243819286b276768372838632813261322130 box12112_31_gram470_run0_eq (box12112_31_gram470_run32_eq)

def box12112_31_gram470 : Tree 12 := .close 34 0xb342b432428184314321213032b7b3874296b873b263b8326481843164804310b387b873b863b2634031b387b873b863b37243819286b276768372838632813261322130
private theorem box12112_31_gram470_checked : box12112_31_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram469_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram470_run (by decide +kernel)

private def box12112_31_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram469_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_31_gram471_run0 : Option (Grid 12) := box12112_31_gram471_run0Rows.map Grid.ofRows
private theorem box12112_31_gram471_run0_eq : (box12112_31_gram469_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130)) = box12112_31_gram471_run0 := by decide +kernel

private theorem box12112_31_gram471_run : box12112_31_gram469_right.bind (run row12112Orientation.signs 11 0x43626432428184314321431042104031438181322130) = box12112_31_gram471_run0 :=
  box12112_31_gram471_run0_eq

def box12112_31_gram471 : Tree 12 := .close 11 0x43626432428184314321431042104031438181322130
private theorem box12112_31_gram471_checked : box12112_31_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram471_run (by decide +kernel)

def box12112_31_gram469 : Tree 12 := .split 4 0x8163863242858652 2 3 (46133835949478) box12112_31_gram470 box12112_31_gram471
private theorem box12112_31_gram469_checked : box12112_31_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram469_run box12112_31_gram469_left_eq box12112_31_gram469_right_eq box12112_31_gram470_checked box12112_31_gram471_checked

def box12112_31_gram443 : Tree 12 := .split 3 0x653261326130 2 8 (-97653386698534) box12112_31_gram444 box12112_31_gram469
theorem box12112_31_gram443_checked : box12112_31_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram443_run box12112_31_gram443_left_eq box12112_31_gram443_right_eq box12112_31_gram444_checked box12112_31_gram469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

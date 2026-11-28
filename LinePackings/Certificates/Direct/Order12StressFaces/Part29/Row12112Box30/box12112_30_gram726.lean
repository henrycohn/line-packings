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
private def box12112_30_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram692_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_30_gram726_run0 : Option (Grid 12) := box12112_30_gram726_run0Rows.map Grid.ofRows
private theorem box12112_30_gram726_run0_eq : (box12112_30_gram692_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_30_gram726_run0 := by decide +kernel

private theorem box12112_30_gram726_run : box12112_30_gram692_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_30_gram726_run0 :=
  box12112_30_gram726_run0_eq

private def box12112_30_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram726_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram726_left : Option (Grid 12) := box12112_30_gram726_leftRows.map Grid.ofRows
private theorem box12112_30_gram726_left_eq : splitChild? row12112Orientation.signs box12112_30_gram726_run0 0 0 2 3 (41831480650853) false = box12112_30_gram726_left := by decide +kernel

private def box12112_30_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram726_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram726_right : Option (Grid 12) := box12112_30_gram726_rightRows.map Grid.ofRows
private theorem box12112_30_gram726_right_eq : splitChild? row12112Orientation.signs box12112_30_gram726_run0 0 0 2 3 (41831480650853) true = box12112_30_gram726_right := by decide +kernel

private def box12112_30_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram726_left.bind (run row12112Orientation.signs 31 0xa632a2b8a8b5a3b5b832b532b873b263b372b263b372a3b65386a365b263b37265328132b1305386b2638163b063b37286327283b2638652653261322130))).map Grid.toRows)
private def box12112_30_gram727_run0 : Option (Grid 12) := box12112_30_gram727_run0Rows.map Grid.ofRows
private theorem box12112_30_gram727_run0_eq : (box12112_30_gram726_left.bind (run row12112Orientation.signs 31 0xa632a2b8a8b5a3b5b832b532b873b263b372b263b372a3b65386a365b263b37265328132b1305386b2638163b063b37286327283b2638652653261322130)) = box12112_30_gram727_run0 := by decide +kernel

private theorem box12112_30_gram727_run : box12112_30_gram726_left.bind (run row12112Orientation.signs 31 0xa632a2b8a8b5a3b5b832b532b873b263b372b263b372a3b65386a365b263b37265328132b1305386b2638163b063b37286327283b2638652653261322130) = box12112_30_gram727_run0 :=
  box12112_30_gram727_run0_eq

private def box12112_30_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram727_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram727_left : Option (Grid 12) := box12112_30_gram727_leftRows.map Grid.ofRows
private theorem box12112_30_gram727_left_eq : splitChild? row12112Orientation.signs box12112_30_gram727_run0 0 0 3 6 (33540154705774) false = box12112_30_gram727_left := by decide +kernel

private def box12112_30_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram727_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram727_right : Option (Grid 12) := box12112_30_gram727_rightRows.map Grid.ofRows
private theorem box12112_30_gram727_right_eq : splitChild? row12112Orientation.signs box12112_30_gram727_run0 0 0 3 6 (33540154705774) true = box12112_30_gram727_right := by decide +kernel

private def box12112_30_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram727_left.bind (run row12112Orientation.signs 19 0x51bab1a5b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163863265326132))).map Grid.toRows)
private def box12112_30_gram728_run0 : Option (Grid 12) := box12112_30_gram728_run0Rows.map Grid.ofRows
private theorem box12112_30_gram728_run0_eq : (box12112_30_gram727_left.bind (run row12112Orientation.signs 19 0x51bab1a5b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163863265326132)) = box12112_30_gram728_run0 := by decide +kernel

private theorem box12112_30_gram728_run : box12112_30_gram727_left.bind (run row12112Orientation.signs 19 0x51bab1a5b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163863265326132) = box12112_30_gram728_run0 :=
  box12112_30_gram728_run0_eq

def box12112_30_gram728 : Tree 12 := .close 19 0x51bab1a5b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163863265326132
private theorem box12112_30_gram728_checked : box12112_30_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram727_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram728_run (by decide +kernel)

private def box12112_30_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram727_right.bind (run row12112Orientation.signs 12 0x51bab1a5b5636532b13251325386a1865163a63286326132))).map Grid.toRows)
private def box12112_30_gram729_run0 : Option (Grid 12) := box12112_30_gram729_run0Rows.map Grid.ofRows
private theorem box12112_30_gram729_run0_eq : (box12112_30_gram727_right.bind (run row12112Orientation.signs 12 0x51bab1a5b5636532b13251325386a1865163a63286326132)) = box12112_30_gram729_run0 := by decide +kernel

private theorem box12112_30_gram729_run : box12112_30_gram727_right.bind (run row12112Orientation.signs 12 0x51bab1a5b5636532b13251325386a1865163a63286326132) = box12112_30_gram729_run0 :=
  box12112_30_gram729_run0_eq

def box12112_30_gram729 : Tree 12 := .close 12 0x51bab1a5b5636532b13251325386a1865163a63286326132
private theorem box12112_30_gram729_checked : box12112_30_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram729_run (by decide +kernel)

def box12112_30_gram727 : Tree 12 := .split 31 0xa632a2b8a8b5a3b5b832b532b873b263b372b263b372a3b65386a365b263b37265328132b1305386b2638163b063b37286327283b2638652653261322130 3 6 (33540154705774) box12112_30_gram728 box12112_30_gram729
private theorem box12112_30_gram727_checked : box12112_30_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram727_run box12112_30_gram727_left_eq box12112_30_gram727_right_eq box12112_30_gram728_checked box12112_30_gram729_checked

private def box12112_30_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram726_right.bind (run row12112Orientation.signs 6 0x7283b1628652653261322130))).map Grid.toRows)
private def box12112_30_gram730_run0 : Option (Grid 12) := box12112_30_gram730_run0Rows.map Grid.ofRows
private theorem box12112_30_gram730_run0_eq : (box12112_30_gram726_right.bind (run row12112Orientation.signs 6 0x7283b1628652653261322130)) = box12112_30_gram730_run0 := by decide +kernel

private theorem box12112_30_gram730_run : box12112_30_gram726_right.bind (run row12112Orientation.signs 6 0x7283b1628652653261322130) = box12112_30_gram730_run0 :=
  box12112_30_gram730_run0_eq

private def box12112_30_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram730_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram730_left : Option (Grid 12) := box12112_30_gram730_leftRows.map Grid.ofRows
private theorem box12112_30_gram730_left_eq : splitChild? row12112Orientation.signs box12112_30_gram730_run0 0 0 3 6 (33540154705774) false = box12112_30_gram730_left := by decide +kernel

private def box12112_30_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram730_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram730_right : Option (Grid 12) := box12112_30_gram730_rightRows.map Grid.ofRows
private theorem box12112_30_gram730_right_eq : splitChild? row12112Orientation.signs box12112_30_gram730_run0 0 0 3 6 (33540154705774) true = box12112_30_gram730_right := by decide +kernel

private def box12112_30_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram730_left.bind (run row12112Orientation.signs 4 0x7563768381636132))).map Grid.toRows)
private def box12112_30_gram731_run0 : Option (Grid 12) := box12112_30_gram731_run0Rows.map Grid.ofRows
private theorem box12112_30_gram731_run0_eq : (box12112_30_gram730_left.bind (run row12112Orientation.signs 4 0x7563768381636132)) = box12112_30_gram731_run0 := by decide +kernel

private theorem box12112_30_gram731_run : box12112_30_gram730_left.bind (run row12112Orientation.signs 4 0x7563768381636132) = box12112_30_gram731_run0 :=
  box12112_30_gram731_run0_eq

private def box12112_30_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram731_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram731_left : Option (Grid 12) := box12112_30_gram731_leftRows.map Grid.ofRows
private theorem box12112_30_gram731_left_eq : splitChild? row12112Orientation.signs box12112_30_gram731_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram731_left := by decide +kernel

private def box12112_30_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram731_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram731_right : Option (Grid 12) := box12112_30_gram731_rightRows.map Grid.ofRows
private theorem box12112_30_gram731_right_eq : splitChild? row12112Orientation.signs box12112_30_gram731_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram731_right := by decide +kernel

private def box12112_30_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram731_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b37271327283b263b3727285b2639172753272857283))).map Grid.toRows)
private def box12112_30_gram732_run0 : Option (Grid 12) := box12112_30_gram732_run0Rows.map Grid.ofRows
private theorem box12112_30_gram732_run0_eq : (box12112_30_gram731_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b37271327283b263b3727285b2639172753272857283)) = box12112_30_gram732_run0 := by decide +kernel

private theorem box12112_30_gram732_run : box12112_30_gram731_left.bind (run row12112Orientation.signs 15 0xb372b263b372b263b37271327283b263b3727285b2639172753272857283) = box12112_30_gram732_run0 :=
  box12112_30_gram732_run0_eq

private def box12112_30_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram732_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram732_left : Option (Grid 12) := box12112_30_gram732_leftRows.map Grid.ofRows
private theorem box12112_30_gram732_left_eq : splitChild? row12112Orientation.signs box12112_30_gram732_run0 0 0 2 3 (47809034999479) false = box12112_30_gram732_left := by decide +kernel

private def box12112_30_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram732_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram732_right : Option (Grid 12) := box12112_30_gram732_rightRows.map Grid.ofRows
private theorem box12112_30_gram732_right_eq : splitChild? row12112Orientation.signs box12112_30_gram732_run0 0 0 2 3 (47809034999479) true = box12112_30_gram732_right := by decide +kernel

private def box12112_30_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram732_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b172a15271325132a2b1b1a5a19472839183b563b2635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram733_run0 : Option (Grid 12) := box12112_30_gram733_run0Rows.map Grid.ofRows
private theorem box12112_30_gram733_run0_eq : (box12112_30_gram732_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b172a15271325132a2b1b1a5a19472839183b563b2635382b37293626532b1328132513292712130)) = box12112_30_gram733_run0 := by decide +kernel

private theorem box12112_30_gram733_run : box12112_30_gram732_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b172a15271325132a2b1b1a5a19472839183b563b2635382b37293626532b1328132513292712130) = box12112_30_gram733_run0 :=
  box12112_30_gram733_run0_eq

def box12112_30_gram733 : Tree 12 := .close 23 0xb1a5b563b372b172a15271325132a2b1b1a5a19472839183b563b2635382b37293626532b1328132513292712130
private theorem box12112_30_gram733_checked : box12112_30_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram733_run (by decide +kernel)

private def box12112_30_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram732_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram734_run0 : Option (Grid 12) := box12112_30_gram734_run0Rows.map Grid.ofRows
private theorem box12112_30_gram734_run0_eq : (box12112_30_gram732_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b5639362b1328132513292712130)) = box12112_30_gram734_run0 := by decide +kernel

private theorem box12112_30_gram734_run : box12112_30_gram732_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b5639362b1328132513292712130) = box12112_30_gram734_run0 :=
  box12112_30_gram734_run0_eq

def box12112_30_gram734 : Tree 12 := .close 11 0x51bab1a5a1949183b5639362b1328132513292712130
private theorem box12112_30_gram734_checked : box12112_30_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram734_run (by decide +kernel)

def box12112_30_gram732 : Tree 12 := .split 15 0xb372b263b372b263b37271327283b263b3727285b2639172753272857283 2 3 (47809034999479) box12112_30_gram733 box12112_30_gram734
private theorem box12112_30_gram732_checked : box12112_30_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram732_run box12112_30_gram732_left_eq box12112_30_gram732_right_eq box12112_30_gram733_checked box12112_30_gram734_checked

private def box12112_30_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram731_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b863b563a182b372a6326532b13251325386a8b5a365a265b863b563b263b3726532b27676837283538286328132))).map Grid.toRows)
private def box12112_30_gram735_run0 : Option (Grid 12) := box12112_30_gram735_run0Rows.map Grid.ofRows
private theorem box12112_30_gram735_run0_eq : (box12112_30_gram731_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b863b563a182b372a6326532b13251325386a8b5a365a265b863b563b263b3726532b27676837283538286328132)) = box12112_30_gram735_run0 := by decide +kernel

private theorem box12112_30_gram735_run : box12112_30_gram731_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b863b563a182b372a6326532b13251325386a8b5a365a265b863b563b263b3726532b27676837283538286328132) = box12112_30_gram735_run0 :=
  box12112_30_gram735_run0_eq

def box12112_30_gram735 : Tree 12 := .close 29 0x51baa1b8a186a8b5b1a5b873b863b563a182b372a6326532b13251325386a8b5a365a265b863b563b263b3726532b27676837283538286328132
private theorem box12112_30_gram735_checked : box12112_30_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram731_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram735_run (by decide +kernel)

def box12112_30_gram731 : Tree 12 := .split 4 0x7563768381636132 2 8 (-130922616308686) box12112_30_gram732 box12112_30_gram735
private theorem box12112_30_gram731_checked : box12112_30_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram731_run box12112_30_gram731_left_eq box12112_30_gram731_right_eq box12112_30_gram732_checked box12112_30_gram735_checked

private def box12112_30_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram730_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683865265326032))).map Grid.toRows)
private def box12112_30_gram736_run0 : Option (Grid 12) := box12112_30_gram736_run0Rows.map Grid.ofRows
private theorem box12112_30_gram736_run0_eq : (box12112_30_gram730_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683865265326032)) = box12112_30_gram736_run0 := by decide +kernel

private theorem box12112_30_gram736_run : box12112_30_gram730_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683865265326032) = box12112_30_gram736_run0 :=
  box12112_30_gram736_run0_eq

private def box12112_30_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram736_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram736_left : Option (Grid 12) := box12112_30_gram736_leftRows.map Grid.ofRows
private theorem box12112_30_gram736_left_eq : splitChild? row12112Orientation.signs box12112_30_gram736_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram736_left := by decide +kernel

private def box12112_30_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram736_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram736_right : Option (Grid 12) := box12112_30_gram736_rightRows.map Grid.ofRows
private theorem box12112_30_gram736_right_eq : splitChild? row12112Orientation.signs box12112_30_gram736_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram736_right := by decide +kernel

private def box12112_30_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram736_left.bind (run row12112Orientation.signs 11 0xa0b6b372b263b372917271327283b263b0635082b372))).map Grid.toRows)
private def box12112_30_gram737_run0 : Option (Grid 12) := box12112_30_gram737_run0Rows.map Grid.ofRows
private theorem box12112_30_gram737_run0_eq : (box12112_30_gram736_left.bind (run row12112Orientation.signs 11 0xa0b6b372b263b372917271327283b263b0635082b372)) = box12112_30_gram737_run0 := by decide +kernel

private theorem box12112_30_gram737_run : box12112_30_gram736_left.bind (run row12112Orientation.signs 11 0xa0b6b372b263b372917271327283b263b0635082b372) = box12112_30_gram737_run0 :=
  box12112_30_gram737_run0_eq

private def box12112_30_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram737_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram737_left : Option (Grid 12) := box12112_30_gram737_leftRows.map Grid.ofRows
private theorem box12112_30_gram737_left_eq : splitChild? row12112Orientation.signs box12112_30_gram737_run0 0 0 2 3 (47809034999479) false = box12112_30_gram737_left := by decide +kernel

private def box12112_30_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram737_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram737_right : Option (Grid 12) := box12112_30_gram737_rightRows.map Grid.ofRows
private theorem box12112_30_gram737_right_eq : splitChild? row12112Orientation.signs box12112_30_gram737_run0 0 0 2 3 (47809034999479) true = box12112_30_gram737_right := by decide +kernel

private def box12112_30_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram737_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372653271325132a150a0b8a086a8b57283b863b563806350635382b372a632863265325132b03260322130))).map Grid.toRows)
private def box12112_30_gram738_run0 : Option (Grid 12) := box12112_30_gram738_run0Rows.map Grid.ofRows
private theorem box12112_30_gram738_run0_eq : (box12112_30_gram737_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372653271325132a150a0b8a086a8b57283b863b563806350635382b372a632863265325132b03260322130)) = box12112_30_gram738_run0 := by decide +kernel

private theorem box12112_30_gram738_run : box12112_30_gram737_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372653271325132a150a0b8a086a8b57283b863b563806350635382b372a632863265325132b03260322130) = box12112_30_gram738_run0 :=
  box12112_30_gram738_run0_eq

def box12112_30_gram738 : Tree 12 := .close 26 0x21b7b1a5b563b263b372653271325132a150a0b8a086a8b57283b863b563806350635382b372a632863265325132b03260322130
private theorem box12112_30_gram738_checked : box12112_30_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram737_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram738_run (by decide +kernel)

private def box12112_30_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram737_right.bind (run row12112Orientation.signs 29 0x51baa1b5b1a5a1949183b563b3729362a1526532b1325132a2b19271a251b1a5a19472839183b563b263538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram739_run0 : Option (Grid 12) := box12112_30_gram739_run0Rows.map Grid.ofRows
private theorem box12112_30_gram739_run0_eq : (box12112_30_gram737_right.bind (run row12112Orientation.signs 29 0x51baa1b5b1a5a1949183b563b3729362a1526532b1325132a2b19271a251b1a5a19472839183b563b263538293626532b1328132513292712130)) = box12112_30_gram739_run0 := by decide +kernel

private theorem box12112_30_gram739_run : box12112_30_gram737_right.bind (run row12112Orientation.signs 29 0x51baa1b5b1a5a1949183b563b3729362a1526532b1325132a2b19271a251b1a5a19472839183b563b263538293626532b1328132513292712130) = box12112_30_gram739_run0 :=
  box12112_30_gram739_run0_eq

def box12112_30_gram739 : Tree 12 := .close 29 0x51baa1b5b1a5a1949183b563b3729362a1526532b1325132a2b19271a251b1a5a19472839183b563b263538293626532b1328132513292712130
private theorem box12112_30_gram739_checked : box12112_30_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram737_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram739_run (by decide +kernel)

def box12112_30_gram737 : Tree 12 := .split 11 0xa0b6b372b263b372917271327283b263b0635082b372 2 3 (47809034999479) box12112_30_gram738 box12112_30_gram739
private theorem box12112_30_gram737_checked : box12112_30_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram736_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram737_run box12112_30_gram737_left_eq box12112_30_gram737_right_eq box12112_30_gram738_checked box12112_30_gram739_checked

private def box12112_30_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram736_right.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8a0b85386a186a8b5b1a5b873b863b563b263b063b372b1729362a052a63265328132713251325032a3b6538692867283b26381638063506353825082b3728632))).map Grid.toRows)
private def box12112_30_gram740_run0 : Option (Grid 12) := box12112_30_gram740_run0Rows.map Grid.ofRows
private theorem box12112_30_gram740_run0_eq : (box12112_30_gram736_right.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8a0b85386a186a8b5b1a5b873b863b563b263b063b372b1729362a052a63265328132713251325032a3b6538692867283b26381638063506353825082b3728632)) = box12112_30_gram740_run0 := by decide +kernel

private def box12112_30_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram740_run0.bind (run row12112Orientation.signs 13 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8))).map Grid.toRows)
private def box12112_30_gram740_run32 : Option (Grid 12) := box12112_30_gram740_run32Rows.map Grid.ofRows
private theorem box12112_30_gram740_run32_eq : (box12112_30_gram740_run0.bind (run row12112Orientation.signs 13 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8)) = box12112_30_gram740_run32 := by decide +kernel

private theorem box12112_30_gram740_run : box12112_30_gram736_right.bind (run row12112Orientation.signs 45 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8a0b85386a186a8b5b1a5b873b863b563b263b063b372b1729362a052a63265328132713251325032a3b6538692867283b26381638063506353825082b3728632) = box12112_30_gram740_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8a0b85386a186a8b5b1a5b873b863b563b263b063b372b1729362a052a63265328132713251325032a3b6538692867283b26381638063506353825082b3728632 box12112_30_gram740_run0_eq (box12112_30_gram740_run32_eq)

def box12112_30_gram740 : Tree 12 := .close 45 0x51a4a1949183a1b2a1528152b13251325461a251a15051baa2b8a0b85386a186a8b5b1a5b873b863b563b263b063b372b1729362a052a63265328132713251325032a3b6538692867283b26381638063506353825082b3728632
private theorem box12112_30_gram740_checked : box12112_30_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram740_run (by decide +kernel)

def box12112_30_gram736 : Tree 12 := .split 13 0xb263b372b263b372b263b37272857563b2637683865265326032 2 8 (-130922616308686) box12112_30_gram737 box12112_30_gram740
private theorem box12112_30_gram736_checked : box12112_30_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram730_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram736_run box12112_30_gram736_left_eq box12112_30_gram736_right_eq box12112_30_gram737_checked box12112_30_gram740_checked

def box12112_30_gram730 : Tree 12 := .split 6 0x7283b1628652653261322130 3 6 (33540154705774) box12112_30_gram731 box12112_30_gram736
private theorem box12112_30_gram730_checked : box12112_30_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram730_run box12112_30_gram730_left_eq box12112_30_gram730_right_eq box12112_30_gram731_checked box12112_30_gram736_checked

def box12112_30_gram726 : Tree 12 := .split 1 0x7285 2 3 (41831480650853) box12112_30_gram727 box12112_30_gram730
theorem box12112_30_gram726_checked : box12112_30_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram692_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram726_run box12112_30_gram726_left_eq box12112_30_gram726_right_eq box12112_30_gram727_checked box12112_30_gram730_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

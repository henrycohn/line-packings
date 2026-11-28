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
private def box12112_31_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram293_right.bind (run row12112Orientation.signs 13 0x75327132927172857532752172837263b1628132613251322130))).map Grid.toRows)
private def box12112_31_gram335_run0 : Option (Grid 12) := box12112_31_gram335_run0Rows.map Grid.ofRows
private theorem box12112_31_gram335_run0_eq : (box12112_31_gram293_right.bind (run row12112Orientation.signs 13 0x75327132927172857532752172837263b1628132613251322130)) = box12112_31_gram335_run0 := by decide +kernel

private theorem box12112_31_gram335_run : box12112_31_gram293_right.bind (run row12112Orientation.signs 13 0x75327132927172857532752172837263b1628132613251322130) = box12112_31_gram335_run0 :=
  box12112_31_gram335_run0_eq

private def box12112_31_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram335_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram335_left : Option (Grid 12) := box12112_31_gram335_leftRows.map Grid.ofRows
private theorem box12112_31_gram335_left_eq : splitChild? row12112Orientation.signs box12112_31_gram335_run0 0 0 3 6 (10520234941155) false = box12112_31_gram335_left := by decide +kernel

private def box12112_31_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram335_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram335_right : Option (Grid 12) := box12112_31_gram335_rightRows.map Grid.ofRows
private theorem box12112_31_gram335_right_eq : splitChild? row12112Orientation.signs box12112_31_gram335_run0 0 0 3 6 (10520234941155) true = box12112_31_gram335_right := by decide +kernel

private def box12112_31_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram335_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132))).map Grid.toRows)
private def box12112_31_gram336_run0 : Option (Grid 12) := box12112_31_gram336_run0Rows.map Grid.ofRows
private theorem box12112_31_gram336_run0_eq : (box12112_31_gram335_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132)) = box12112_31_gram336_run0 := by decide +kernel

private theorem box12112_31_gram336_run : box12112_31_gram335_left.bind (run row12112Orientation.signs 6 0xb3878673b863936286326132) = box12112_31_gram336_run0 :=
  box12112_31_gram336_run0_eq

private def box12112_31_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram336_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram336_left : Option (Grid 12) := box12112_31_gram336_leftRows.map Grid.ofRows
private theorem box12112_31_gram336_left_eq : splitChild? row12112Orientation.signs box12112_31_gram336_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram336_left := by decide +kernel

private def box12112_31_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram336_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram336_right : Option (Grid 12) := box12112_31_gram336_rightRows.map Grid.ofRows
private theorem box12112_31_gram336_right_eq : splitChild? row12112Orientation.signs box12112_31_gram336_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram336_right := by decide +kernel

private def box12112_31_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram336_left.bind (run row12112Orientation.signs 4 0x8196918386328132))).map Grid.toRows)
private def box12112_31_gram337_run0 : Option (Grid 12) := box12112_31_gram337_run0Rows.map Grid.ofRows
private theorem box12112_31_gram337_run0_eq : (box12112_31_gram336_left.bind (run row12112Orientation.signs 4 0x8196918386328132)) = box12112_31_gram337_run0 := by decide +kernel

private theorem box12112_31_gram337_run : box12112_31_gram336_left.bind (run row12112Orientation.signs 4 0x8196918386328132) = box12112_31_gram337_run0 :=
  box12112_31_gram337_run0_eq

def box12112_31_gram337 : Tree 12 := .close 4 0x8196918386328132
private theorem box12112_31_gram337_checked : box12112_31_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram337_run (by decide +kernel)

private def box12112_31_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram336_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b263b372936292719183b263b37293629271928691838673b263b372763271327285b26350828132))).map Grid.toRows)
private def box12112_31_gram338_run0 : Option (Grid 12) := box12112_31_gram338_run0Rows.map Grid.ofRows
private theorem box12112_31_gram338_run0_eq : (box12112_31_gram336_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b263b372936292719183b263b37293629271928691838673b263b372763271327285b26350828132)) = box12112_31_gram338_run0 := by decide +kernel

private def box12112_31_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram338_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372))).map Grid.toRows)
private def box12112_31_gram338_run32 : Option (Grid 12) := box12112_31_gram338_run32Rows.map Grid.ofRows
private theorem box12112_31_gram338_run32_eq : (box12112_31_gram338_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372)) = box12112_31_gram338_run32 := by decide +kernel

private theorem box12112_31_gram338_run : box12112_31_gram336_right.bind (run row12112Orientation.signs 38 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b263b372936292719183b263b37293629271928691838673b263b372763271327285b26350828132) = box12112_31_gram338_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b263b372936292719183b263b37293629271928691838673b263b372763271327285b26350828132 box12112_31_gram338_run0_eq (box12112_31_gram338_run32_eq)

private def box12112_31_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram338_run32 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram338_left : Option (Grid 12) := box12112_31_gram338_leftRows.map Grid.ofRows
private theorem box12112_31_gram338_left_eq : splitChild? row12112Orientation.signs box12112_31_gram338_run32 0 0 2 3 (48142616650169) false = box12112_31_gram338_left := by decide +kernel

private def box12112_31_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram338_run32 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram338_right : Option (Grid 12) := box12112_31_gram338_rightRows.map Grid.ofRows
private theorem box12112_31_gram338_right_eq : splitChild? row12112Orientation.signs box12112_31_gram338_run32 0 0 2 3 (48142616650169) true = box12112_31_gram338_right := by decide +kernel

private def box12112_31_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram338_left.bind (run row12112Orientation.signs 32 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263b372b132a132b032a371a721b321a3b7b1a5b563b263b063b372805271325032a251a051a721b321b1a57283b563b263b37250626532713251326032a0212130))).map Grid.toRows)
private def box12112_31_gram339_run0 : Option (Grid 12) := box12112_31_gram339_run0Rows.map Grid.ofRows
private theorem box12112_31_gram339_run0_eq : (box12112_31_gram338_left.bind (run row12112Orientation.signs 32 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263b372b132a132b032a371a721b321a3b7b1a5b563b263b063b372805271325032a251a051a721b321b1a57283b563b263b37250626532713251326032a0212130)) = box12112_31_gram339_run0 := by decide +kernel

private def box12112_31_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram339_run0.bind (run row12112Orientation.signs 17 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263))).map Grid.toRows)
private def box12112_31_gram339_run32 : Option (Grid 12) := box12112_31_gram339_run32Rows.map Grid.ofRows
private theorem box12112_31_gram339_run32_eq : (box12112_31_gram339_run0.bind (run row12112Orientation.signs 17 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263)) = box12112_31_gram339_run32 := by decide +kernel

private theorem box12112_31_gram339_run : box12112_31_gram338_left.bind (run row12112Orientation.signs 49 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263b372b132a132b032a371a721b321a3b7b1a5b563b263b063b372805271325032a251a051a721b321b1a57283b563b263b37250626532713251326032a0212130) = box12112_31_gram339_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263b372b132a132b032a371a721b321a3b7b1a5b563b263b063b372805271325032a251a051a721b321b1a57283b563b263b37250626532713251326032a0212130 box12112_31_gram339_run0_eq (box12112_31_gram339_run32_eq)

def box12112_31_gram339 : Tree 12 := .close 49 0x21a3a253a3b2b3a2a352a2b1a251a3215321a15051baa0b8a8b5b1a5b873b563b263b372b132a132b032a371a721b321a3b7b1a5b563b263b063b372805271325032a251a051a721b321b1a57283b563b263b37250626532713251326032a0212130
private theorem box12112_31_gram339_checked : box12112_31_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram339_run (by decide +kernel)

private def box12112_31_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram338_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691839362815286328132613292712130))).map Grid.toRows)
private def box12112_31_gram340_run0 : Option (Grid 12) := box12112_31_gram340_run0Rows.map Grid.ofRows
private theorem box12112_31_gram340_run0_eq : (box12112_31_gram338_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691839362815286328132613292712130)) = box12112_31_gram340_run0 := by decide +kernel

private theorem box12112_31_gram340_run : box12112_31_gram338_right.bind (run row12112Orientation.signs 13 0x6198819686916198819691839362815286328132613292712130) = box12112_31_gram340_run0 :=
  box12112_31_gram340_run0_eq

def box12112_31_gram340 : Tree 12 := .close 13 0x6198819686916198819691839362815286328132613292712130
private theorem box12112_31_gram340_checked : box12112_31_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram340_run (by decide +kernel)

def box12112_31_gram338 : Tree 12 := .split 38 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b263b372936292719183b263b37293629271928691838673b263b372763271327285b26350828132 2 3 (48142616650169) box12112_31_gram339 box12112_31_gram340
private theorem box12112_31_gram338_checked : box12112_31_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram338_run box12112_31_gram338_left_eq box12112_31_gram338_right_eq box12112_31_gram339_checked box12112_31_gram340_checked

def box12112_31_gram336 : Tree 12 := .split 6 0xb3878673b863936286326132 2 8 (-153676122173987) box12112_31_gram337 box12112_31_gram338
private theorem box12112_31_gram336_checked : box12112_31_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram336_run box12112_31_gram336_left_eq box12112_31_gram336_right_eq box12112_31_gram337_checked box12112_31_gram338_checked

private def box12112_31_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram335_right.bind (run row12112Orientation.signs 7 0x9362927191838673936276326132))).map Grid.toRows)
private def box12112_31_gram341_run0 : Option (Grid 12) := box12112_31_gram341_run0Rows.map Grid.ofRows
private theorem box12112_31_gram341_run0_eq : (box12112_31_gram335_right.bind (run row12112Orientation.signs 7 0x9362927191838673936276326132)) = box12112_31_gram341_run0 := by decide +kernel

private theorem box12112_31_gram341_run : box12112_31_gram335_right.bind (run row12112Orientation.signs 7 0x9362927191838673936276326132) = box12112_31_gram341_run0 :=
  box12112_31_gram341_run0_eq

private def box12112_31_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram341_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram341_left : Option (Grid 12) := box12112_31_gram341_leftRows.map Grid.ofRows
private theorem box12112_31_gram341_left_eq : splitChild? row12112Orientation.signs box12112_31_gram341_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram341_left := by decide +kernel

private def box12112_31_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram341_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram341_right : Option (Grid 12) := box12112_31_gram341_rightRows.map Grid.ofRows
private theorem box12112_31_gram341_right_eq : splitChild? row12112Orientation.signs box12112_31_gram341_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram341_right := by decide +kernel

private def box12112_31_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram341_left.bind (run row12112Orientation.signs 14 0x91839382936281329261326121303298619881969286918386328132))).map Grid.toRows)
private def box12112_31_gram342_run0 : Option (Grid 12) := box12112_31_gram342_run0Rows.map Grid.ofRows
private theorem box12112_31_gram342_run0_eq : (box12112_31_gram341_left.bind (run row12112Orientation.signs 14 0x91839382936281329261326121303298619881969286918386328132)) = box12112_31_gram342_run0 := by decide +kernel

private theorem box12112_31_gram342_run : box12112_31_gram341_left.bind (run row12112Orientation.signs 14 0x91839382936281329261326121303298619881969286918386328132) = box12112_31_gram342_run0 :=
  box12112_31_gram342_run0_eq

def box12112_31_gram342 : Tree 12 := .close 14 0x91839382936281329261326121303298619881969286918386328132
private theorem box12112_31_gram342_checked : box12112_31_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram342_run (by decide +kernel)

private def box12112_31_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram341_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_31_gram343_run0 : Option (Grid 12) := box12112_31_gram343_run0Rows.map Grid.ofRows
private theorem box12112_31_gram343_run0_eq : (box12112_31_gram341_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_31_gram343_run0 := by decide +kernel

private theorem box12112_31_gram343_run : box12112_31_gram341_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263) = box12112_31_gram343_run0 :=
  box12112_31_gram343_run0_eq

private def box12112_31_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram343_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram343_left : Option (Grid 12) := box12112_31_gram343_leftRows.map Grid.ofRows
private theorem box12112_31_gram343_left_eq : splitChild? row12112Orientation.signs box12112_31_gram343_run0 0 0 2 3 (48142616650169) false = box12112_31_gram343_left := by decide +kernel

private def box12112_31_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram343_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram343_right : Option (Grid 12) := box12112_31_gram343_rightRows.map Grid.ofRows
private theorem box12112_31_gram343_right_eq : splitChild? row12112Orientation.signs box12112_31_gram343_run0 0 0 2 3 (48142616650169) true = box12112_31_gram343_right := by decide +kernel

private def box12112_31_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram343_left.bind (run row12112Orientation.signs 15 0xb1a5b563532151bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_31_gram344_run0 : Option (Grid 12) := box12112_31_gram344_run0Rows.map Grid.ofRows
private theorem box12112_31_gram344_run0_eq : (box12112_31_gram343_left.bind (run row12112Orientation.signs 15 0xb1a5b563532151bab1a5a1949183b563b37293626532b132813251322130)) = box12112_31_gram344_run0 := by decide +kernel

private theorem box12112_31_gram344_run : box12112_31_gram343_left.bind (run row12112Orientation.signs 15 0xb1a5b563532151bab1a5a1949183b563b37293626532b132813251322130) = box12112_31_gram344_run0 :=
  box12112_31_gram344_run0_eq

def box12112_31_gram344 : Tree 12 := .close 15 0xb1a5b563532151bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_31_gram344_checked : box12112_31_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram344_run (by decide +kernel)

private def box12112_31_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram343_right.bind (run row12112Orientation.signs 32 0x51bab1a4b483b873b563b372a152b132a2b184914391b3218196b1a5a19491838673b563b2635382b37293628152863276326532b13281326132513292712130))).map Grid.toRows)
private def box12112_31_gram345_run0 : Option (Grid 12) := box12112_31_gram345_run0Rows.map Grid.ofRows
private theorem box12112_31_gram345_run0_eq : (box12112_31_gram343_right.bind (run row12112Orientation.signs 32 0x51bab1a4b483b873b563b372a152b132a2b184914391b3218196b1a5a19491838673b563b2635382b37293628152863276326532b13281326132513292712130)) = box12112_31_gram345_run0 := by decide +kernel

private theorem box12112_31_gram345_run : box12112_31_gram343_right.bind (run row12112Orientation.signs 32 0x51bab1a4b483b873b563b372a152b132a2b184914391b3218196b1a5a19491838673b563b2635382b37293628152863276326532b13281326132513292712130) = box12112_31_gram345_run0 :=
  box12112_31_gram345_run0_eq

def box12112_31_gram345 : Tree 12 := .close 32 0x51bab1a4b483b873b563b372a152b132a2b184914391b3218196b1a5a19491838673b563b2635382b37293628152863276326532b13281326132513292712130
private theorem box12112_31_gram345_checked : box12112_31_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram345_run (by decide +kernel)

def box12112_31_gram343 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b3727285b263 2 3 (48142616650169) box12112_31_gram344 box12112_31_gram345
private theorem box12112_31_gram343_checked : box12112_31_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram343_run box12112_31_gram343_left_eq box12112_31_gram343_right_eq box12112_31_gram344_checked box12112_31_gram345_checked

def box12112_31_gram341 : Tree 12 := .split 7 0x9362927191838673936276326132 2 8 (-153676122173987) box12112_31_gram342 box12112_31_gram343
private theorem box12112_31_gram341_checked : box12112_31_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram341_run box12112_31_gram341_left_eq box12112_31_gram341_right_eq box12112_31_gram342_checked box12112_31_gram343_checked

def box12112_31_gram335 : Tree 12 := .split 13 0x75327132927172857532752172837263b1628132613251322130 3 6 (10520234941155) box12112_31_gram336 box12112_31_gram341
theorem box12112_31_gram335_checked : box12112_31_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram293_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram335_run box12112_31_gram335_left_eq box12112_31_gram335_right_eq box12112_31_gram336_checked box12112_31_gram341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

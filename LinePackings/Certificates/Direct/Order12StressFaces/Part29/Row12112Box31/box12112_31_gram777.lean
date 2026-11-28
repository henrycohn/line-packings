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
private def box12112_31_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram747_right.bind (run row12112Orientation.signs 13 0x7285753271327285756376837283b16286328132613251322130))).map Grid.toRows)
private def box12112_31_gram777_run0 : Option (Grid 12) := box12112_31_gram777_run0Rows.map Grid.ofRows
private theorem box12112_31_gram777_run0_eq : (box12112_31_gram747_right.bind (run row12112Orientation.signs 13 0x7285753271327285756376837283b16286328132613251322130)) = box12112_31_gram777_run0 := by decide +kernel

private theorem box12112_31_gram777_run : box12112_31_gram747_right.bind (run row12112Orientation.signs 13 0x7285753271327285756376837283b16286328132613251322130) = box12112_31_gram777_run0 :=
  box12112_31_gram777_run0_eq

private def box12112_31_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram777_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram777_left : Option (Grid 12) := box12112_31_gram777_leftRows.map Grid.ofRows
private theorem box12112_31_gram777_left_eq : splitChild? row12112Orientation.signs box12112_31_gram777_run0 0 0 3 6 (33953014083306) false = box12112_31_gram777_left := by decide +kernel

private def box12112_31_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram777_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram777_right : Option (Grid 12) := box12112_31_gram777_rightRows.map Grid.ofRows
private theorem box12112_31_gram777_right_eq : splitChild? row12112Orientation.signs box12112_31_gram777_run0 0 0 3 6 (33953014083306) true = box12112_31_gram777_right := by decide +kernel

private def box12112_31_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram777_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372936292719183b26393629271867376326132))).map Grid.toRows)
private def box12112_31_gram778_run0 : Option (Grid 12) := box12112_31_gram778_run0Rows.map Grid.ofRows
private theorem box12112_31_gram778_run0_eq : (box12112_31_gram777_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372936292719183b26393629271867376326132)) = box12112_31_gram778_run0 := by decide +kernel

private theorem box12112_31_gram778_run : box12112_31_gram777_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372936292719183b26393629271867376326132) = box12112_31_gram778_run0 :=
  box12112_31_gram778_run0_eq

private def box12112_31_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram778_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram778_left : Option (Grid 12) := box12112_31_gram778_leftRows.map Grid.ofRows
private theorem box12112_31_gram778_left_eq : splitChild? row12112Orientation.signs box12112_31_gram778_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram778_left := by decide +kernel

private def box12112_31_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram778_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram778_right : Option (Grid 12) := box12112_31_gram778_rightRows.map Grid.ofRows
private theorem box12112_31_gram778_right_eq : splitChild? row12112Orientation.signs box12112_31_gram778_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram778_right := by decide +kernel

private def box12112_31_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram778_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4b4837183b5635163b872b372b172a1726532b1327132849143919381a251a721512061988196a2857285a1947583728391837183b263b38253825082b372b83286328132))).map Grid.toRows)
private def box12112_31_gram779_run0 : Option (Grid 12) := box12112_31_gram779_run0Rows.map Grid.ofRows
private theorem box12112_31_gram779_run0_eq : (box12112_31_gram778_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4b4837183b5635163b872b372b172a1726532b1327132849143919381a251a721512061988196a2857285a1947583728391837183b263b38253825082b372b83286328132)) = box12112_31_gram779_run0 := by decide +kernel

private def box12112_31_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram779_run0.bind (run row12112Orientation.signs 5 0x51baa1b7b1a4b4837183))).map Grid.toRows)
private def box12112_31_gram779_run32 : Option (Grid 12) := box12112_31_gram779_run32Rows.map Grid.ofRows
private theorem box12112_31_gram779_run32_eq : (box12112_31_gram779_run0.bind (run row12112Orientation.signs 5 0x51baa1b7b1a4b4837183)) = box12112_31_gram779_run32 := by decide +kernel

private theorem box12112_31_gram779_run : box12112_31_gram778_left.bind (run row12112Orientation.signs 37 0x51baa1b7b1a4b4837183b5635163b872b372b172a1726532b1327132849143919381a251a721512061988196a2857285a1947583728391837183b263b38253825082b372b83286328132) = box12112_31_gram779_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b7b1a4b4837183b5635163b872b372b172a1726532b1327132849143919381a251a721512061988196a2857285a1947583728391837183b263b38253825082b372b83286328132 box12112_31_gram779_run0_eq (box12112_31_gram779_run32_eq)

def box12112_31_gram779 : Tree 12 := .close 37 0x51baa1b7b1a4b4837183b5635163b872b372b172a1726532b1327132849143919381a251a721512061988196a2857285a1947583728391837183b263b38253825082b372b83286328132
private theorem box12112_31_gram779_checked : box12112_31_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram778_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram779_run (by decide +kernel)

private def box12112_31_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram778_right.bind (run row12112Orientation.signs 11 0xa1949183b263b372b263b37293627132927172855082))).map Grid.toRows)
private def box12112_31_gram780_run0 : Option (Grid 12) := box12112_31_gram780_run0Rows.map Grid.ofRows
private theorem box12112_31_gram780_run0_eq : (box12112_31_gram778_right.bind (run row12112Orientation.signs 11 0xa1949183b263b372b263b37293627132927172855082)) = box12112_31_gram780_run0 := by decide +kernel

private theorem box12112_31_gram780_run : box12112_31_gram778_right.bind (run row12112Orientation.signs 11 0xa1949183b263b372b263b37293627132927172855082) = box12112_31_gram780_run0 :=
  box12112_31_gram780_run0_eq

private def box12112_31_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram780_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram780_left : Option (Grid 12) := box12112_31_gram780_leftRows.map Grid.ofRows
private theorem box12112_31_gram780_left_eq : splitChild? row12112Orientation.signs box12112_31_gram780_run0 0 0 2 3 (48142616650169) false = box12112_31_gram780_left := by decide +kernel

private def box12112_31_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram780_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram780_right : Option (Grid 12) := box12112_31_gram780_rightRows.map Grid.ofRows
private theorem box12112_31_gram780_right_eq : splitChild? row12112Orientation.signs box12112_31_gram780_run0 0 0 2 3 (48142616650169) true = box12112_31_gram780_right := by decide +kernel

private def box12112_31_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram780_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a0b7a8b5b1a5a1949183b563b263b0637063b3729362806250628652b83276326532b13281325132b03270326032a7212130))).map Grid.toRows)
private def box12112_31_gram781_run0 : Option (Grid 12) := box12112_31_gram781_run0Rows.map Grid.ofRows
private theorem box12112_31_gram781_run0_eq : (box12112_31_gram780_left.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a0b7a8b5b1a5a1949183b563b263b0637063b3729362806250628652b83276326532b13281325132b03270326032a7212130)) = box12112_31_gram781_run0 := by decide +kernel

private def box12112_31_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram781_run0.bind (run row12112Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12112_31_gram781_run32 : Option (Grid 12) := box12112_31_gram781_run32Rows.map Grid.ofRows
private theorem box12112_31_gram781_run32_eq : (box12112_31_gram781_run0.bind (run row12112Orientation.signs 1 0xa052)) = box12112_31_gram781_run32 := by decide +kernel

private theorem box12112_31_gram781_run : box12112_31_gram780_left.bind (run row12112Orientation.signs 33 0xa0525032a2b1a0515321a15051baa0b8a0b7a8b5b1a5a1949183b563b263b0637063b3729362806250628652b83276326532b13281325132b03270326032a7212130) = box12112_31_gram781_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa0525032a2b1a0515321a15051baa0b8a0b7a8b5b1a5a1949183b563b263b0637063b3729362806250628652b83276326532b13281325132b03270326032a7212130 box12112_31_gram781_run0_eq (box12112_31_gram781_run32_eq)

def box12112_31_gram781 : Tree 12 := .close 33 0xa0525032a2b1a0515321a15051baa0b8a0b7a8b5b1a5a1949183b563b263b0637063b3729362806250628652b83276326532b13281325132b03270326032a7212130
private theorem box12112_31_gram781_checked : box12112_31_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram780_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram781_run (by decide +kernel)

private def box12112_31_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram780_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b56353826532b132813251322130))).map Grid.toRows)
private def box12112_31_gram782_run0 : Option (Grid 12) := box12112_31_gram782_run0Rows.map Grid.ofRows
private theorem box12112_31_gram782_run0_eq : (box12112_31_gram780_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b56353826532b132813251322130)) = box12112_31_gram782_run0 := by decide +kernel

private theorem box12112_31_gram782_run : box12112_31_gram780_right.bind (run row12112Orientation.signs 12 0x805151bab1a5a1949183b56353826532b132813251322130) = box12112_31_gram782_run0 :=
  box12112_31_gram782_run0_eq

def box12112_31_gram782 : Tree 12 := .close 12 0x805151bab1a5a1949183b56353826532b132813251322130
private theorem box12112_31_gram782_checked : box12112_31_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram780_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram782_run (by decide +kernel)

def box12112_31_gram780 : Tree 12 := .split 11 0xa1949183b263b372b263b37293627132927172855082 2 3 (48142616650169) box12112_31_gram781 box12112_31_gram782
private theorem box12112_31_gram780_checked : box12112_31_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram778_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram780_run box12112_31_gram780_left_eq box12112_31_gram780_right_eq box12112_31_gram781_checked box12112_31_gram782_checked

def box12112_31_gram778 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372936292719183b26393629271867376326132 2 8 (-153676122173987) box12112_31_gram779 box12112_31_gram780
private theorem box12112_31_gram778_checked : box12112_31_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram777_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram778_run box12112_31_gram778_left_eq box12112_31_gram778_right_eq box12112_31_gram779_checked box12112_31_gram780_checked

private def box12112_31_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram777_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636132))).map Grid.toRows)
private def box12112_31_gram783_run0 : Option (Grid 12) := box12112_31_gram783_run0Rows.map Grid.ofRows
private theorem box12112_31_gram783_run0_eq : (box12112_31_gram777_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636132)) = box12112_31_gram783_run0 := by decide +kernel

private theorem box12112_31_gram783_run : box12112_31_gram777_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263b372b2636132) = box12112_31_gram783_run0 :=
  box12112_31_gram783_run0_eq

private def box12112_31_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram783_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram783_left : Option (Grid 12) := box12112_31_gram783_leftRows.map Grid.ofRows
private theorem box12112_31_gram783_left_eq : splitChild? row12112Orientation.signs box12112_31_gram783_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram783_left := by decide +kernel

private def box12112_31_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram783_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram783_right : Option (Grid 12) := box12112_31_gram783_rightRows.map Grid.ofRows
private theorem box12112_31_gram783_right_eq : splitChild? row12112Orientation.signs box12112_31_gram783_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram783_right := by decide +kernel

private def box12112_31_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram783_left.bind (run row12112Orientation.signs 31 0x51baa1b88196a8b5b1a591838673b563b872b372a1729362b83276326532b132513292719286a2857285a1947583728391837183b2635382b37286328132))).map Grid.toRows)
private def box12112_31_gram784_run0 : Option (Grid 12) := box12112_31_gram784_run0Rows.map Grid.ofRows
private theorem box12112_31_gram784_run0_eq : (box12112_31_gram783_left.bind (run row12112Orientation.signs 31 0x51baa1b88196a8b5b1a591838673b563b872b372a1729362b83276326532b132513292719286a2857285a1947583728391837183b2635382b37286328132)) = box12112_31_gram784_run0 := by decide +kernel

private theorem box12112_31_gram784_run : box12112_31_gram783_left.bind (run row12112Orientation.signs 31 0x51baa1b88196a8b5b1a591838673b563b872b372a1729362b83276326532b132513292719286a2857285a1947583728391837183b2635382b37286328132) = box12112_31_gram784_run0 :=
  box12112_31_gram784_run0_eq

def box12112_31_gram784 : Tree 12 := .close 31 0x51baa1b88196a8b5b1a591838673b563b872b372a1729362b83276326532b132513292719286a2857285a1947583728391837183b2635382b37286328132
private theorem box12112_31_gram784_checked : box12112_31_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram783_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram784_run (by decide +kernel)

private def box12112_31_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram783_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082))).map Grid.toRows)
private def box12112_31_gram785_run0 : Option (Grid 12) := box12112_31_gram785_run0Rows.map Grid.ofRows
private theorem box12112_31_gram785_run0_eq : (box12112_31_gram783_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082)) = box12112_31_gram785_run0 := by decide +kernel

private theorem box12112_31_gram785_run : box12112_31_gram783_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082) = box12112_31_gram785_run0 :=
  box12112_31_gram785_run0_eq

private def box12112_31_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram785_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram785_left : Option (Grid 12) := box12112_31_gram785_leftRows.map Grid.ofRows
private theorem box12112_31_gram785_left_eq : splitChild? row12112Orientation.signs box12112_31_gram785_run0 0 0 2 3 (48142616650169) false = box12112_31_gram785_left := by decide +kernel

private def box12112_31_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram785_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram785_right : Option (Grid 12) := box12112_31_gram785_rightRows.map Grid.ofRows
private theorem box12112_31_gram785_right_eq : splitChild? row12112Orientation.signs box12112_31_gram785_run0 0 0 2 3 (48142616650169) true = box12112_31_gram785_right := by decide +kernel

private def box12112_31_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram785_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a1949183b563b263b872b3729362b132b03250329271a0b672839183b263b063b3729362806250628652b832a6326532813271325132603292712130))).map Grid.toRows)
private def box12112_31_gram786_run0 : Option (Grid 12) := box12112_31_gram786_run0Rows.map Grid.ofRows
private theorem box12112_31_gram786_run0_eq : (box12112_31_gram785_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a1949183b563b263b872b3729362b132b03250329271a0b672839183b263b063b3729362806250628652b832a6326532813271325132603292712130)) = box12112_31_gram786_run0 := by decide +kernel

private def box12112_31_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram786_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b563b372a152b132a2b1b321a150a0b8))).map Grid.toRows)
private def box12112_31_gram786_run32 : Option (Grid 12) := box12112_31_gram786_run32Rows.map Grid.ofRows
private theorem box12112_31_gram786_run32_eq : (box12112_31_gram786_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b563b372a152b132a2b1b321a150a0b8)) = box12112_31_gram786_run32 := by decide +kernel

private theorem box12112_31_gram786_run : box12112_31_gram785_left.bind (run row12112Orientation.signs 42 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a1949183b563b263b872b3729362b132b03250329271a0b672839183b263b063b3729362806250628652b832a6326532813271325132603292712130) = box12112_31_gram786_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a1949183b563b263b872b3729362b132b03250329271a0b672839183b263b063b3729362806250628652b832a6326532813271325132603292712130 box12112_31_gram786_run0_eq (box12112_31_gram786_run32_eq)

def box12112_31_gram786 : Tree 12 := .close 42 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a1949183b563b263b872b3729362b132b03250329271a0b672839183b263b063b3729362806250628652b832a6326532813271325132603292712130
private theorem box12112_31_gram786_checked : box12112_31_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram786_run (by decide +kernel)

private def box12112_31_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram785_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382b37293626532b132813251322130))).map Grid.toRows)
private def box12112_31_gram787_run0 : Option (Grid 12) := box12112_31_gram787_run0Rows.map Grid.ofRows
private theorem box12112_31_gram787_run0_eq : (box12112_31_gram785_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382b37293626532b132813251322130)) = box12112_31_gram787_run0 := by decide +kernel

private theorem box12112_31_gram787_run : box12112_31_gram785_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b5635382b37293626532b132813251322130) = box12112_31_gram787_run0 :=
  box12112_31_gram787_run0_eq

def box12112_31_gram787 : Tree 12 := .close 13 0x51bab1a5a1949183b5635382b37293626532b132813251322130
private theorem box12112_31_gram787_checked : box12112_31_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram787_run (by decide +kernel)

def box12112_31_gram785 : Tree 12 := .split 6 0xb263b372b263b37272855082 2 3 (48142616650169) box12112_31_gram786 box12112_31_gram787
private theorem box12112_31_gram785_checked : box12112_31_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram783_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram785_run box12112_31_gram785_left_eq box12112_31_gram785_right_eq box12112_31_gram786_checked box12112_31_gram787_checked

def box12112_31_gram783 : Tree 12 := .split 12 0xb263b372b263b372b263b37293629271b263b372b2636132 2 8 (-153676122173987) box12112_31_gram784 box12112_31_gram785
private theorem box12112_31_gram783_checked : box12112_31_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram777_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram783_run box12112_31_gram783_left_eq box12112_31_gram783_right_eq box12112_31_gram784_checked box12112_31_gram785_checked

def box12112_31_gram777 : Tree 12 := .split 13 0x7285753271327285756376837283b16286328132613251322130 3 6 (33953014083306) box12112_31_gram778 box12112_31_gram783
theorem box12112_31_gram777_checked : box12112_31_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram747_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram777_run box12112_31_gram777_left_eq box12112_31_gram777_right_eq box12112_31_gram778_checked box12112_31_gram783_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

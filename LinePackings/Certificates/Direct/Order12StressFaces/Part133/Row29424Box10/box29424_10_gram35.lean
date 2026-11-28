module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_10_gram35_run : box29424_10_gram15_right.bind (run row29424Orientation.signs 0 0x0) = box29424_10_gram15_right :=
  run_from_zero row29424Orientation.signs 0 box29424_10_gram15_right

private def box29424_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram15_right 0 0 2 4 (-137044384843830) false).map Grid.toRows)
private def box29424_10_gram35_left : Option (Grid 12) := box29424_10_gram35_leftRows.map Grid.ofRows
private theorem box29424_10_gram35_left_eq : splitChild? row29424Orientation.signs box29424_10_gram15_right 0 0 2 4 (-137044384843830) false = box29424_10_gram35_left := by decide +kernel

private def box29424_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram15_right 0 0 2 4 (-137044384843830) true).map Grid.toRows)
private def box29424_10_gram35_right : Option (Grid 12) := box29424_10_gram35_rightRows.map Grid.ofRows
private theorem box29424_10_gram35_right_eq : splitChild? row29424Orientation.signs box29424_10_gram15_right 0 0 2 4 (-137044384843830) true = box29424_10_gram35_right := by decide +kernel

private def box29424_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram35_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_10_gram36_run0 : Option (Grid 12) := box29424_10_gram36_run0Rows.map Grid.ofRows
private theorem box29424_10_gram36_run0_eq : (box29424_10_gram35_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_10_gram36_run0 := by decide +kernel

private theorem box29424_10_gram36_run : box29424_10_gram35_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_10_gram36_run0 :=
  box29424_10_gram36_run0_eq

def box29424_10_gram36 : Tree 12 := .close 1 0x4120
private theorem box29424_10_gram36_checked : box29424_10_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram36_run (by decide +kernel)

private def box29424_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042))).map Grid.toRows)
private def box29424_10_gram37_run0 : Option (Grid 12) := box29424_10_gram37_run0Rows.map Grid.ofRows
private theorem box29424_10_gram37_run0_eq : (box29424_10_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042)) = box29424_10_gram37_run0 := by decide +kernel

private theorem box29424_10_gram37_run : box29424_10_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042) = box29424_10_gram37_run0 :=
  box29424_10_gram37_run0_eq

private def box29424_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram37_run0 0 0 0 8 (187359685151461) false).map Grid.toRows)
private def box29424_10_gram37_left : Option (Grid 12) := box29424_10_gram37_leftRows.map Grid.ofRows
private theorem box29424_10_gram37_left_eq : splitChild? row29424Orientation.signs box29424_10_gram37_run0 0 0 0 8 (187359685151461) false = box29424_10_gram37_left := by decide +kernel

private def box29424_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram37_run0 0 0 0 8 (187359685151461) true).map Grid.toRows)
private def box29424_10_gram37_right : Option (Grid 12) := box29424_10_gram37_rightRows.map Grid.ofRows
private theorem box29424_10_gram37_right_eq : splitChild? row29424Orientation.signs box29424_10_gram37_run0 0 0 0 8 (187359685151461) true = box29424_10_gram37_right := by decide +kernel

private def box29424_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_10_gram38_run0 : Option (Grid 12) := box29424_10_gram38_run0Rows.map Grid.ofRows
private theorem box29424_10_gram38_run0_eq : (box29424_10_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_10_gram38_run0 := by decide +kernel

private theorem box29424_10_gram38_run : box29424_10_gram37_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_10_gram38_run0 :=
  box29424_10_gram38_run0_eq

private def box29424_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram38_run0 0 0 2 4 (-119807692111997) false).map Grid.toRows)
private def box29424_10_gram38_left : Option (Grid 12) := box29424_10_gram38_leftRows.map Grid.ofRows
private theorem box29424_10_gram38_left_eq : splitChild? row29424Orientation.signs box29424_10_gram38_run0 0 0 2 4 (-119807692111997) false = box29424_10_gram38_left := by decide +kernel

private def box29424_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram38_run0 0 0 2 4 (-119807692111997) true).map Grid.toRows)
private def box29424_10_gram38_right : Option (Grid 12) := box29424_10_gram38_rightRows.map Grid.ofRows
private theorem box29424_10_gram38_right_eq : splitChild? row29424Orientation.signs box29424_10_gram38_run0 0 0 2 4 (-119807692111997) true = box29424_10_gram38_right := by decide +kernel

private def box29424_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420))).map Grid.toRows)
private def box29424_10_gram39_run0 : Option (Grid 12) := box29424_10_gram39_run0Rows.map Grid.ofRows
private theorem box29424_10_gram39_run0_eq : (box29424_10_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420)) = box29424_10_gram39_run0 := by decide +kernel

private theorem box29424_10_gram39_run : box29424_10_gram38_left.bind (run row29424Orientation.signs 17 0x6174217471407082867284728764a672837271627642876183213240814021408420) = box29424_10_gram39_run0 :=
  box29424_10_gram39_run0_eq

private def box29424_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram39_run0 0 0 0 8 (177113688669804) false).map Grid.toRows)
private def box29424_10_gram39_left : Option (Grid 12) := box29424_10_gram39_leftRows.map Grid.ofRows
private theorem box29424_10_gram39_left_eq : splitChild? row29424Orientation.signs box29424_10_gram39_run0 0 0 0 8 (177113688669804) false = box29424_10_gram39_left := by decide +kernel

private def box29424_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram39_run0 0 0 0 8 (177113688669804) true).map Grid.toRows)
private def box29424_10_gram39_right : Option (Grid 12) := box29424_10_gram39_rightRows.map Grid.ofRows
private theorem box29424_10_gram39_right_eq : splitChild? row29424Orientation.signs box29424_10_gram39_run0 0 0 0 8 (177113688669804) true = box29424_10_gram39_right := by decide +kernel

private def box29424_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram39_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970a470617421749043a9829782a0729732913294819281a47173417140a098a287a186b165a6849043978270828742913290326581948192813280834081408420))).map Grid.toRows)
private def box29424_10_gram40_run0 : Option (Grid 12) := box29424_10_gram40_run0Rows.map Grid.ofRows
private theorem box29424_10_gram40_run0_eq : (box29424_10_gram39_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970a470617421749043a9829782a0729732913294819281a47173417140a098a287a186b165a6849043978270828742913290326581948192813280834081408420)) = box29424_10_gram40_run0 := by decide +kernel

private def box29424_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram40_run0.bind (run row29424Orientation.signs 14 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970))).map Grid.toRows)
private def box29424_10_gram40_run32 : Option (Grid 12) := box29424_10_gram40_run32Rows.map Grid.ofRows
private theorem box29424_10_gram40_run32_eq : (box29424_10_gram40_run0.bind (run row29424Orientation.signs 14 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970)) = box29424_10_gram40_run32 := by decide +kernel

private theorem box29424_10_gram40_run : box29424_10_gram39_left.bind (run row29424Orientation.signs 46 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970a470617421749043a9829782a0729732913294819281a47173417140a098a287a186b165a6849043978270828742913290326581948192813280834081408420) = box29424_10_gram40_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970a470617421749043a9829782a0729732913294819281a47173417140a098a287a186b165a6849043978270828742913290326581948192813280834081408420 box29424_10_gram40_run0_eq (box29424_10_gram40_run32_eq)

def box29424_10_gram40 : Tree 12 := .close 46 0x91b6b1a5ba84b891a470a198b496a084913296819281b8619421a970a470617421749043a9829782a0729732913294819281a47173417140a098a287a186b165a6849043978270828742913290326581948192813280834081408420
private theorem box29424_10_gram40_checked : box29424_10_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram40_run (by decide +kernel)

private def box29424_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram39_right.bind (run row29424Orientation.signs 12 0xb165913292818130a2878742913265819281328083408140))).map Grid.toRows)
private def box29424_10_gram41_run0 : Option (Grid 12) := box29424_10_gram41_run0Rows.map Grid.ofRows
private theorem box29424_10_gram41_run0_eq : (box29424_10_gram39_right.bind (run row29424Orientation.signs 12 0xb165913292818130a2878742913265819281328083408140)) = box29424_10_gram41_run0 := by decide +kernel

private theorem box29424_10_gram41_run : box29424_10_gram39_right.bind (run row29424Orientation.signs 12 0xb165913292818130a2878742913265819281328083408140) = box29424_10_gram41_run0 :=
  box29424_10_gram41_run0_eq

private def box29424_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram41_run0 0 0 2 4 (-128426038477914) false).map Grid.toRows)
private def box29424_10_gram41_left : Option (Grid 12) := box29424_10_gram41_leftRows.map Grid.ofRows
private theorem box29424_10_gram41_left_eq : splitChild? row29424Orientation.signs box29424_10_gram41_run0 0 0 2 4 (-128426038477914) false = box29424_10_gram41_left := by decide +kernel

private def box29424_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram41_run0 0 0 2 4 (-128426038477914) true).map Grid.toRows)
private def box29424_10_gram41_right : Option (Grid 12) := box29424_10_gram41_rightRows.map Grid.ofRows
private theorem box29424_10_gram41_right_eq : splitChild? row29424Orientation.signs box29424_10_gram41_run0 0 0 2 4 (-128426038477914) true = box29424_10_gram41_right := by decide +kernel

private def box29424_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram41_left.bind (run row29424Orientation.signs 32 0xb196b1a5ba73ba63b763b392a392a192a982a382a372913296819281b261734063408140a687a287b396a68461742174a672867284726072b7627162706287427642604291329681632132408420))).map Grid.toRows)
private def box29424_10_gram42_run0 : Option (Grid 12) := box29424_10_gram42_run0Rows.map Grid.ofRows
private theorem box29424_10_gram42_run0_eq : (box29424_10_gram41_left.bind (run row29424Orientation.signs 32 0xb196b1a5ba73ba63b763b392a392a192a982a382a372913296819281b261734063408140a687a287b396a68461742174a672867284726072b7627162706287427642604291329681632132408420)) = box29424_10_gram42_run0 := by decide +kernel

private def box29424_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram42_run0.bind (run row29424Orientation.signs 7 0xb196b1a5ba73ba63b763b392a392))).map Grid.toRows)
private def box29424_10_gram42_run32 : Option (Grid 12) := box29424_10_gram42_run32Rows.map Grid.ofRows
private theorem box29424_10_gram42_run32_eq : (box29424_10_gram42_run0.bind (run row29424Orientation.signs 7 0xb196b1a5ba73ba63b763b392a392)) = box29424_10_gram42_run32 := by decide +kernel

private theorem box29424_10_gram42_run : box29424_10_gram41_left.bind (run row29424Orientation.signs 39 0xb196b1a5ba73ba63b763b392a392a192a982a382a372913296819281b261734063408140a687a287b396a68461742174a672867284726072b7627162706287427642604291329681632132408420) = box29424_10_gram42_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0xb196b1a5ba73ba63b763b392a392a192a982a382a372913296819281b261734063408140a687a287b396a68461742174a672867284726072b7627162706287427642604291329681632132408420 box29424_10_gram42_run0_eq (box29424_10_gram42_run32_eq)

def box29424_10_gram42 : Tree 12 := .close 39 0xb196b1a5ba73ba63b763b392a392a192a982a382a372913296819281b261734063408140a687a287b396a68461742174a672867284726072b7627162706287427642604291329681632132408420
private theorem box29424_10_gram42_checked : box29424_10_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram42_run (by decide +kernel)

private def box29424_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram41_right.bind (run row29424Orientation.signs 32 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732913265b196819281a671a47173419621942181407140a287b19661749782a6828672847271627062874276426042913296819281324196218621814021408420))).map Grid.toRows)
private def box29424_10_gram43_run0 : Option (Grid 12) := box29424_10_gram43_run0Rows.map Grid.ofRows
private theorem box29424_10_gram43_run0_eq : (box29424_10_gram41_right.bind (run row29424Orientation.signs 32 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732913265b196819281a671a47173419621942181407140a287b19661749782a6828672847271627062874276426042913296819281324196218621814021408420)) = box29424_10_gram43_run0 := by decide +kernel

private def box29424_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram43_run0.bind (run row29424Orientation.signs 22 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732))).map Grid.toRows)
private def box29424_10_gram43_run32 : Option (Grid 12) := box29424_10_gram43_run32Rows.map Grid.ofRows
private theorem box29424_10_gram43_run32_eq : (box29424_10_gram43_run0.bind (run row29424Orientation.signs 22 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732)) = box29424_10_gram43_run32 := by decide +kernel

private theorem box29424_10_gram43_run : box29424_10_gram41_right.bind (run row29424Orientation.signs 54 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732913265b196819281a671a47173419621942181407140a287b19661749782a6828672847271627062874276426042913296819281324196218621814021408420) = box29424_10_gram43_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732913265b196819281a671a47173419621942181407140a287b19661749782a6828672847271627062874276426042913296819281324196218621814021408420 box29424_10_gram43_run0_eq (box29424_10_gram43_run32_eq)

def box29424_10_gram43 : Tree 12 := .close 54 0xa681a651a198a1b5ba84913265b1b8919281b861a970a470a098b496b196a086b165a68461749043a0729732913265b196819281a671a47173419621942181407140a287b19661749782a6828672847271627062874276426042913296819281324196218621814021408420
private theorem box29424_10_gram43_checked : box29424_10_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram43_run (by decide +kernel)

def box29424_10_gram41 : Tree 12 := .split 12 0xb165913292818130a2878742913265819281328083408140 2 4 (-128426038477914) box29424_10_gram42 box29424_10_gram43
private theorem box29424_10_gram41_checked : box29424_10_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram41_run box29424_10_gram41_left_eq box29424_10_gram41_right_eq box29424_10_gram42_checked box29424_10_gram43_checked

def box29424_10_gram39 : Tree 12 := .split 17 0x6174217471407082867284728764a672837271627642876183213240814021408420 0 8 (177113688669804) box29424_10_gram40 box29424_10_gram41
private theorem box29424_10_gram39_checked : box29424_10_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram39_run box29424_10_gram39_left_eq box29424_10_gram39_right_eq box29424_10_gram40_checked box29424_10_gram41_checked

private def box29424_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram38_right.bind (run row29424Orientation.signs 32 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a47152615231632160213240a186a6846174976432419621862194217340714021402174a672b76270626042928171408130b286a2842174607476427042834181408420))).map Grid.toRows)
private def box29424_10_gram44_run0 : Option (Grid 12) := box29424_10_gram44_run0Rows.map Grid.ofRows
private theorem box29424_10_gram44_run0_eq : (box29424_10_gram38_right.bind (run row29424Orientation.signs 32 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a47152615231632160213240a186a6846174976432419621862194217340714021402174a672b76270626042928171408130b286a2842174607476427042834181408420)) = box29424_10_gram44_run0 := by decide +kernel

private def box29424_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram44_run0.bind (run row29424Orientation.signs 23 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a4715261))).map Grid.toRows)
private def box29424_10_gram44_run32 : Option (Grid 12) := box29424_10_gram44_run32Rows.map Grid.ofRows
private theorem box29424_10_gram44_run32_eq : (box29424_10_gram44_run0.bind (run row29424Orientation.signs 23 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a4715261)) = box29424_10_gram44_run32 := by decide +kernel

private theorem box29424_10_gram44_run : box29424_10_gram38_right.bind (run row29424Orientation.signs 55 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a47152615231632160213240a186a6846174976432419621862194217340714021402174a672b76270626042928171408130b286a2842174607476427042834181408420) = box29424_10_gram44_run32 :=
  run_from_eq row29424Orientation.signs 32 23 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a47152615231632160213240a186a6846174976432419621862194217340714021402174a672b76270626042928171408130b286a2842174607476427042834181408420 box29424_10_gram44_run0_eq (box29424_10_gram44_run32_eq)

private def box29424_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram44_run32 0 0 0 8 (177113688669804) false).map Grid.toRows)
private def box29424_10_gram44_left : Option (Grid 12) := box29424_10_gram44_leftRows.map Grid.ofRows
private theorem box29424_10_gram44_left_eq : splitChild? row29424Orientation.signs box29424_10_gram44_run32 0 0 0 8 (177113688669804) false = box29424_10_gram44_left := by decide +kernel

private def box29424_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram44_run32 0 0 0 8 (177113688669804) true).map Grid.toRows)
private def box29424_10_gram44_right : Option (Grid 12) := box29424_10_gram44_rightRows.map Grid.ofRows
private theorem box29424_10_gram44_right_eq : splitChild? row29424Orientation.signs box29424_10_gram44_run32 0 0 0 8 (177113688669804) true = box29424_10_gram44_right := by decide +kernel

private def box29424_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram44_left.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970a670a370a398a198a098b196b165a084617490439732928196219421a970a4707340714065b9a098908270829732913296819281862187408140813084208320))).map Grid.toRows)
private def box29424_10_gram45_run0 : Option (Grid 12) := box29424_10_gram45_run0Rows.map Grid.ofRows
private theorem box29424_10_gram45_run0_eq : (box29424_10_gram44_left.bind (run row29424Orientation.signs 32 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970a670a370a398a198a098b196b165a084617490439732928196219421a970a4707340714065b9a098908270829732913296819281862187408140813084208320)) = box29424_10_gram45_run0 := by decide +kernel

private def box29424_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram45_run0.bind (run row29424Orientation.signs 22 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970))).map Grid.toRows)
private def box29424_10_gram45_run32 : Option (Grid 12) := box29424_10_gram45_run32Rows.map Grid.ofRows
private theorem box29424_10_gram45_run32_eq : (box29424_10_gram45_run0.bind (run row29424Orientation.signs 22 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970)) = box29424_10_gram45_run32 := by decide +kernel

private theorem box29424_10_gram45_run : box29424_10_gram44_left.bind (run row29424Orientation.signs 54 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970a670a370a398a198a098b196b165a084617490439732928196219421a970a4707340714065b9a098908270829732913296819281862187408140813084208320) = box29424_10_gram45_run32 :=
  run_from_eq row29424Orientation.signs 32 22 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970a670a370a398a198a098b196b165a084617490439732928196219421a970a4707340714065b9a098908270829732913296819281862187408140813084208320 box29424_10_gram45_run0_eq (box29424_10_gram45_run32_eq)

def box29424_10_gram45 : Tree 12 := .close 54 0x923191b6b1a5ba73b763b392b762b2919281b261a398a198b1a5ba73ba63b763b3929132b26196216321a970a670a370a398a198a098b196b165a084617490439732928196219421a970a4707340714065b9a098908270829732913296819281862187408140813084208320
private theorem box29424_10_gram45_checked : box29424_10_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram45_run (by decide +kernel)

private def box29424_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram44_right.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b762b291b261a398b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b196908296729732913290329681928186218140813084208320))).map Grid.toRows)
private def box29424_10_gram46_run0 : Option (Grid 12) := box29424_10_gram46_run0Rows.map Grid.ofRows
private theorem box29424_10_gram46_run0_eq : (box29424_10_gram44_right.bind (run row29424Orientation.signs 32 0xb17575b3b7a375a3ba53b392b192b762b291b261a398b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b196908296729732913290329681928186218140813084208320)) = box29424_10_gram46_run0 := by decide +kernel

private def box29424_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram46_run0.bind (run row29424Orientation.signs 5 0xb17575b3b7a375a3ba53))).map Grid.toRows)
private def box29424_10_gram46_run32 : Option (Grid 12) := box29424_10_gram46_run32Rows.map Grid.ofRows
private theorem box29424_10_gram46_run32_eq : (box29424_10_gram46_run0.bind (run row29424Orientation.signs 5 0xb17575b3b7a375a3ba53)) = box29424_10_gram46_run32 := by decide +kernel

private theorem box29424_10_gram46_run : box29424_10_gram44_right.bind (run row29424Orientation.signs 37 0xb17575b3b7a375a3ba53b392b192b762b291b261a398b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b196908296729732913290329681928186218140813084208320) = box29424_10_gram46_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0xb17575b3b7a375a3ba53b392b192b762b291b261a398b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b196908296729732913290329681928186218140813084208320 box29424_10_gram46_run0_eq (box29424_10_gram46_run32_eq)

def box29424_10_gram46 : Tree 12 := .close 37 0xb17575b3b7a375a3ba53b392b192b762b291b261a398b1a5ba73ba63b763b3929281b261a970a670a370a398a198a098b196908296729732913290329681928186218140813084208320
private theorem box29424_10_gram46_checked : box29424_10_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram46_run (by decide +kernel)

def box29424_10_gram44 : Tree 12 := .split 55 0xb165a97065b9a098b3969043962195219421a970a0989043a08290829732913292819421a28491329281a47152615231632160213240a186a6846174976432419621862194217340714021402174a672b76270626042928171408130b286a2842174607476427042834181408420 0 8 (177113688669804) box29424_10_gram45 box29424_10_gram46
private theorem box29424_10_gram44_checked : box29424_10_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram44_run box29424_10_gram44_left_eq box29424_10_gram44_right_eq box29424_10_gram45_checked box29424_10_gram46_checked

def box29424_10_gram38 : Tree 12 := .split 3 0x847287608130 2 4 (-119807692111997) box29424_10_gram39 box29424_10_gram44
private theorem box29424_10_gram38_checked : box29424_10_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram38_run box29424_10_gram38_left_eq box29424_10_gram38_right_eq box29424_10_gram39_checked box29424_10_gram44_checked

private def box29424_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram37_right.bind (run row29424Orientation.signs 3 0x873081308320))).map Grid.toRows)
private def box29424_10_gram47_run0 : Option (Grid 12) := box29424_10_gram47_run0Rows.map Grid.ofRows
private theorem box29424_10_gram47_run0_eq : (box29424_10_gram37_right.bind (run row29424Orientation.signs 3 0x873081308320)) = box29424_10_gram47_run0 := by decide +kernel

private theorem box29424_10_gram47_run : box29424_10_gram37_right.bind (run row29424Orientation.signs 3 0x873081308320) = box29424_10_gram47_run0 :=
  box29424_10_gram47_run0_eq

private def box29424_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram47_run0 0 0 2 4 (-119807692111997) false).map Grid.toRows)
private def box29424_10_gram47_left : Option (Grid 12) := box29424_10_gram47_leftRows.map Grid.ofRows
private theorem box29424_10_gram47_left_eq : splitChild? row29424Orientation.signs box29424_10_gram47_run0 0 0 2 4 (-119807692111997) false = box29424_10_gram47_left := by decide +kernel

private def box29424_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram47_run0 0 0 2 4 (-119807692111997) true).map Grid.toRows)
private def box29424_10_gram47_right : Option (Grid 12) := box29424_10_gram47_rightRows.map Grid.ofRows
private theorem box29424_10_gram47_right_eq : splitChild? row29424Orientation.signs box29424_10_gram47_run0 0 0 2 4 (-119807692111997) true = box29424_10_gram47_right := by decide +kernel

private def box29424_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram47_left.bind (run row29424Orientation.signs 14 0x83418130839292818130832181408472876021746072764260423240))).map Grid.toRows)
private def box29424_10_gram48_run0 : Option (Grid 12) := box29424_10_gram48_run0Rows.map Grid.ofRows
private theorem box29424_10_gram48_run0_eq : (box29424_10_gram47_left.bind (run row29424Orientation.signs 14 0x83418130839292818130832181408472876021746072764260423240)) = box29424_10_gram48_run0 := by decide +kernel

private theorem box29424_10_gram48_run : box29424_10_gram47_left.bind (run row29424Orientation.signs 14 0x83418130839292818130832181408472876021746072764260423240) = box29424_10_gram48_run0 :=
  box29424_10_gram48_run0_eq

private def box29424_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram48_run0 0 0 0 8 (197605681633117) false).map Grid.toRows)
private def box29424_10_gram48_left : Option (Grid 12) := box29424_10_gram48_leftRows.map Grid.ofRows
private theorem box29424_10_gram48_left_eq : splitChild? row29424Orientation.signs box29424_10_gram48_run0 0 0 0 8 (197605681633117) false = box29424_10_gram48_left := by decide +kernel

private def box29424_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram48_run0 0 0 0 8 (197605681633117) true).map Grid.toRows)
private def box29424_10_gram48_right : Option (Grid 12) := box29424_10_gram48_rightRows.map Grid.ofRows
private theorem box29424_10_gram48_right_eq : splitChild? row29424Orientation.signs box29424_10_gram48_run0 0 0 0 8 (197605681633117) true = box29424_10_gram48_right := by decide +kernel

private def box29424_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram48_left.bind (run row29424Orientation.signs 16 0x9132928181308392913292816174217491329281714081307082328083408420))).map Grid.toRows)
private def box29424_10_gram49_run0 : Option (Grid 12) := box29424_10_gram49_run0Rows.map Grid.ofRows
private theorem box29424_10_gram49_run0_eq : (box29424_10_gram48_left.bind (run row29424Orientation.signs 16 0x9132928181308392913292816174217491329281714081307082328083408420)) = box29424_10_gram49_run0 := by decide +kernel

private theorem box29424_10_gram49_run : box29424_10_gram48_left.bind (run row29424Orientation.signs 16 0x9132928181308392913292816174217491329281714081307082328083408420) = box29424_10_gram49_run0 :=
  box29424_10_gram49_run0_eq

private def box29424_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram49_run0 0 0 2 4 (-128426038477914) false).map Grid.toRows)
private def box29424_10_gram49_left : Option (Grid 12) := box29424_10_gram49_leftRows.map Grid.ofRows
private theorem box29424_10_gram49_left_eq : splitChild? row29424Orientation.signs box29424_10_gram49_run0 0 0 2 4 (-128426038477914) false = box29424_10_gram49_left := by decide +kernel

private def box29424_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram49_run0 0 0 2 4 (-128426038477914) true).map Grid.toRows)
private def box29424_10_gram49_right : Option (Grid 12) := box29424_10_gram49_rightRows.map Grid.ofRows
private theorem box29424_10_gram49_right_eq : splitChild? row29424Orientation.signs box29424_10_gram49_run0 0 0 2 4 (-128426038477914) true = box29424_10_gram49_right := by decide +kernel

private def box29424_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram49_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763a670a370a398a198a098a087b3968392a982a382a672a072913290329681928183407340634081406310a287867284726072b76287427642704260429132324021408420))).map Grid.toRows)
private def box29424_10_gram50_run0 : Option (Grid 12) := box29424_10_gram50_run0Rows.map Grid.ofRows
private theorem box29424_10_gram50_run0_eq : (box29424_10_gram49_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763a670a370a398a198a098a087b3968392a982a382a672a072913290329681928183407340634081406310a287867284726072b76287427642704260429132324021408420)) = box29424_10_gram50_run0 := by decide +kernel

private def box29424_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram50_run0.bind (run row29424Orientation.signs 7 0x91b6b1a5ba73ba63b763a670a370))).map Grid.toRows)
private def box29424_10_gram50_run32 : Option (Grid 12) := box29424_10_gram50_run32Rows.map Grid.ofRows
private theorem box29424_10_gram50_run32_eq : (box29424_10_gram50_run0.bind (run row29424Orientation.signs 7 0x91b6b1a5ba73ba63b763a670a370)) = box29424_10_gram50_run32 := by decide +kernel

private theorem box29424_10_gram50_run : box29424_10_gram49_left.bind (run row29424Orientation.signs 39 0x91b6b1a5ba73ba63b763a670a370a398a198a098a087b3968392a982a382a672a072913290329681928183407340634081406310a287867284726072b76287427642704260429132324021408420) = box29424_10_gram50_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0x91b6b1a5ba73ba63b763a670a370a398a198a098a087b3968392a982a382a672a072913290329681928183407340634081406310a287867284726072b76287427642704260429132324021408420 box29424_10_gram50_run0_eq (box29424_10_gram50_run32_eq)

def box29424_10_gram50 : Tree 12 := .close 39 0x91b6b1a5ba73ba63b763a670a370a398a198a098a087b3968392a982a382a672a072913290329681928183407340634081406310a287867284726072b76287427642704260429132324021408420
private theorem box29424_10_gram50_checked : box29424_10_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram50_run (by decide +kernel)

private def box29424_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram49_right.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672716270626042973291329681948192815471734171408130a287a284617421746074839297828672716270628742764270426042913292813280834081408420))).map Grid.toRows)
private def box29424_10_gram51_run0 : Option (Grid 12) := box29424_10_gram51_run0Rows.map Grid.ofRows
private theorem box29424_10_gram51_run0_eq : (box29424_10_gram49_right.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672716270626042973291329681948192815471734171408130a287a284617421746074839297828672716270628742764270426042913292813280834081408420)) = box29424_10_gram51_run0 := by decide +kernel

private def box29424_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram51_run0.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672))).map Grid.toRows)
private def box29424_10_gram51_run32 : Option (Grid 12) := box29424_10_gram51_run32Rows.map Grid.ofRows
private theorem box29424_10_gram51_run32_eq : (box29424_10_gram51_run0.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672)) = box29424_10_gram51_run32 := by decide +kernel

private def box29424_10_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram51_run32.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086))).map Grid.toRows)
private def box29424_10_gram51_run64 : Option (Grid 12) := box29424_10_gram51_run64Rows.map Grid.ofRows
private theorem box29424_10_gram51_run64_eq : (box29424_10_gram51_run32.bind (run row29424Orientation.signs 32 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086)) = box29424_10_gram51_run64 := by decide +kernel

private def box29424_10_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram51_run64.bind (run row29424Orientation.signs 10 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762))).map Grid.toRows)
private def box29424_10_gram51_run96 : Option (Grid 12) := box29424_10_gram51_run96Rows.map Grid.ofRows
private theorem box29424_10_gram51_run96_eq : (box29424_10_gram51_run64.bind (run row29424Orientation.signs 10 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762)) = box29424_10_gram51_run96 := by decide +kernel

private theorem box29424_10_gram51_run : box29424_10_gram49_right.bind (run row29424Orientation.signs 106 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672716270626042973291329681948192815471734171408130a287a284617421746074839297828672716270628742764270426042913292813280834081408420) = box29424_10_gram51_run96 :=
  run_from_eq row29424Orientation.signs 32 74 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672716270626042973291329681948192815471734171408130a287a284617421746074839297828672716270628742764270426042913292813280834081408420 box29424_10_gram51_run0_eq (run_from_eq row29424Orientation.signs 32 42 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672 box29424_10_gram51_run32_eq (run_from_eq row29424Orientation.signs 32 10 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086 box29424_10_gram51_run64_eq (box29424_10_gram51_run96_eq)))

def box29424_10_gram51 : Tree 12 := .close 106 0x71b5b7a5b1a575b3b7a375a3ba73b392b192b762b2919281b261ba517341a3408130a398a198b396b196a1b5b1a5ba84a0847364839271629132b89196819281b861a970a4708130a198a098b496b196a486a086b16561742174904383929082913265b1968194819281a971a961a06163216340714094308130a687b196a186b165a6846584617421749043839297829082a672716270626042973291329681948192815471734171408130a287a284617421746074839297828672716270628742764270426042913292813280834081408420
private theorem box29424_10_gram51_checked : box29424_10_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram51_run (by decide +kernel)

def box29424_10_gram49 : Tree 12 := .split 16 0x9132928181308392913292816174217491329281714081307082328083408420 2 4 (-128426038477914) box29424_10_gram50 box29424_10_gram51
private theorem box29424_10_gram49_checked : box29424_10_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram49_run box29424_10_gram49_left_eq box29424_10_gram49_right_eq box29424_10_gram50_checked box29424_10_gram51_checked

private def box29424_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram48_right.bind (run row29424Orientation.signs 21 0x943081309083839290828672874291329281843081308392913292819132928194218340814081308420))).map Grid.toRows)
private def box29424_10_gram52_run0 : Option (Grid 12) := box29424_10_gram52_run0Rows.map Grid.ofRows
private theorem box29424_10_gram52_run0_eq : (box29424_10_gram48_right.bind (run row29424Orientation.signs 21 0x943081309083839290828672874291329281843081308392913292819132928194218340814081308420)) = box29424_10_gram52_run0 := by decide +kernel

private theorem box29424_10_gram52_run : box29424_10_gram48_right.bind (run row29424Orientation.signs 21 0x943081309083839290828672874291329281843081308392913292819132928194218340814081308420) = box29424_10_gram52_run0 :=
  box29424_10_gram52_run0_eq

private def box29424_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram52_run0 0 0 2 4 (-128426038477914) false).map Grid.toRows)
private def box29424_10_gram52_left : Option (Grid 12) := box29424_10_gram52_leftRows.map Grid.ofRows
private theorem box29424_10_gram52_left_eq : splitChild? row29424Orientation.signs box29424_10_gram52_run0 0 0 2 4 (-128426038477914) false = box29424_10_gram52_left := by decide +kernel

private def box29424_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram52_run0 0 0 2 4 (-128426038477914) true).map Grid.toRows)
private def box29424_10_gram52_right : Option (Grid 12) := box29424_10_gram52_rightRows.map Grid.ofRows
private theorem box29424_10_gram52_right_eq : splitChild? row29424Orientation.signs box29424_10_gram52_run0 0 0 2 4 (-128426038477914) true = box29424_10_gram52_right := by decide +kernel

private def box29424_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram52_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086b165a68461742174a9829782a682a07297329681658194819281714094308130a098a28790838392978286728472716270628742764260429132324021408420))).map Grid.toRows)
private def box29424_10_gram53_run0 : Option (Grid 12) := box29424_10_gram53_run0Rows.map Grid.ofRows
private theorem box29424_10_gram53_run0_eq : (box29424_10_gram52_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086b165a68461742174a9829782a682a07297329681658194819281714094308130a098a28790838392978286728472716270628742764260429132324021408420)) = box29424_10_gram53_run0 := by decide +kernel

private def box29424_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram53_run0.bind (run row29424Orientation.signs 16 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086))).map Grid.toRows)
private def box29424_10_gram53_run32 : Option (Grid 12) := box29424_10_gram53_run32Rows.map Grid.ofRows
private theorem box29424_10_gram53_run32_eq : (box29424_10_gram53_run0.bind (run row29424Orientation.signs 16 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086)) = box29424_10_gram53_run32 := by decide +kernel

private theorem box29424_10_gram53_run : box29424_10_gram52_left.bind (run row29424Orientation.signs 48 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086b165a68461742174a9829782a682a07297329681658194819281714094308130a098a28790838392978286728472716270628742764260429132324021408420) = box29424_10_gram53_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086b165a68461742174a9829782a682a07297329681658194819281714094308130a098a28790838392978286728472716270628742764260429132324021408420 box29424_10_gram53_run0_eq (box29424_10_gram53_run32_eq)

def box29424_10_gram53 : Tree 12 := .close 48 0x91b6b1a5ba84b8919681a470a1989132a471b861a970a198b496b196a186a086b165a68461742174a9829782a682a07297329681658194819281714094308130a098a28790838392978286728472716270628742764260429132324021408420
private theorem box29424_10_gram53_checked : box29424_10_gram53.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram53_run (by decide +kernel)

private def box29424_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram52_right.bind (run row29424Orientation.signs 32 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261714094308430813021303298a098a287b496a2846174607487649043839297829082867271627062874276427042604291329681948192813280834081408420))).map Grid.toRows)
private def box29424_10_gram54_run0 : Option (Grid 12) := box29424_10_gram54_run0Rows.map Grid.ofRows
private theorem box29424_10_gram54_run0_eq : (box29424_10_gram52_right.bind (run row29424Orientation.signs 32 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261714094308430813021303298a098a287b496a2846174607487649043839297829082867271627062874276427042604291329681948192813280834081408420)) = box29424_10_gram54_run0 := by decide +kernel

private def box29424_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram54_run0.bind (run row29424Orientation.signs 32 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261))).map Grid.toRows)
private def box29424_10_gram54_run32 : Option (Grid 12) := box29424_10_gram54_run32Rows.map Grid.ofRows
private theorem box29424_10_gram54_run32_eq : (box29424_10_gram54_run0.bind (run row29424Orientation.signs 32 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261)) = box29424_10_gram54_run32 := by decide +kernel

private def box29424_10_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram54_run32.bind (run row29424Orientation.signs 8 0x61b565a1a671a65165b9a198b196a1b5))).map Grid.toRows)
private def box29424_10_gram54_run64 : Option (Grid 12) := box29424_10_gram54_run64Rows.map Grid.ofRows
private theorem box29424_10_gram54_run64_eq : (box29424_10_gram54_run32.bind (run row29424Orientation.signs 8 0x61b565a1a671a65165b9a198b196a1b5)) = box29424_10_gram54_run64 := by decide +kernel

private theorem box29424_10_gram54_run : box29424_10_gram52_right.bind (run row29424Orientation.signs 72 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261714094308430813021303298a098a287b496a2846174607487649043839297829082867271627062874276427042604291329681948192813280834081408420) = box29424_10_gram54_run64 :=
  run_from_eq row29424Orientation.signs 32 40 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261714094308430813021303298a098a287b496a2846174607487649043839297829082867271627062874276427042604291329681948192813280834081408420 box29424_10_gram54_run0_eq (run_from_eq row29424Orientation.signs 32 8 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261 box29424_10_gram54_run32_eq (box29424_10_gram54_run64_eq))

def box29424_10_gram54 : Tree 12 := .close 72 0x61b565a1a671a65165b9a198b196a1b5ba84a9849132b89196819521a970a47084308130b496b196a086b165b894a68465845284617421748392a082a6728672a47297329132968194819281b8615261714094308430813021303298a098a287b496a2846174607487649043839297829082867271627062874276427042604291329681948192813280834081408420
private theorem box29424_10_gram54_checked : box29424_10_gram54.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram54_run (by decide +kernel)

def box29424_10_gram52 : Tree 12 := .split 21 0x943081309083839290828672874291329281843081308392913292819132928194218340814081308420 2 4 (-128426038477914) box29424_10_gram53 box29424_10_gram54
private theorem box29424_10_gram52_checked : box29424_10_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram52_run box29424_10_gram52_left_eq box29424_10_gram52_right_eq box29424_10_gram53_checked box29424_10_gram54_checked

def box29424_10_gram48 : Tree 12 := .split 14 0x83418130839292818130832181408472876021746072764260423240 0 8 (197605681633117) box29424_10_gram49 box29424_10_gram52
private theorem box29424_10_gram48_checked : box29424_10_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram48_run box29424_10_gram48_left_eq box29424_10_gram48_right_eq box29424_10_gram49_checked box29424_10_gram52_checked

private def box29424_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram47_right.bind (run row29424Orientation.signs 32 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b2619621862195219421632160213240a684a2846174978291329281528152613241874073408140714021408130842021748472706260428761836163408140714061746074847276427042))).map Grid.toRows)
private def box29424_10_gram55_run0 : Option (Grid 12) := box29424_10_gram55_run0Rows.map Grid.ofRows
private theorem box29424_10_gram55_run0_eq : (box29424_10_gram47_right.bind (run row29424Orientation.signs 32 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b2619621862195219421632160213240a684a2846174978291329281528152613241874073408140714021408130842021748472706260428761836163408140714061746074847276427042)) = box29424_10_gram55_run0 := by decide +kernel

private def box29424_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram55_run0.bind (run row29424Orientation.signs 32 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b26196218621952194216321))).map Grid.toRows)
private def box29424_10_gram55_run32 : Option (Grid 12) := box29424_10_gram55_run32Rows.map Grid.ofRows
private theorem box29424_10_gram55_run32_eq : (box29424_10_gram55_run0.bind (run row29424Orientation.signs 32 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b26196218621952194216321)) = box29424_10_gram55_run32 := by decide +kernel

private def box29424_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram55_run32.bind (run row29424Orientation.signs 16 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496))).map Grid.toRows)
private def box29424_10_gram55_run64 : Option (Grid 12) := box29424_10_gram55_run64Rows.map Grid.ofRows
private theorem box29424_10_gram55_run64_eq : (box29424_10_gram55_run32.bind (run row29424Orientation.signs 16 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496)) = box29424_10_gram55_run64 := by decide +kernel

private theorem box29424_10_gram55_run : box29424_10_gram47_right.bind (run row29424Orientation.signs 80 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b2619621862195219421632160213240a684a2846174978291329281528152613241874073408140714021408130842021748472706260428761836163408140714061746074847276427042) = box29424_10_gram55_run64 :=
  run_from_eq row29424Orientation.signs 32 48 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b2619621862195219421632160213240a684a2846174978291329281528152613241874073408140714021408130842021748472706260428761836163408140714061746074847276427042 box29424_10_gram55_run0_eq (run_from_eq row29424Orientation.signs 32 16 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b26196218621952194216321 box29424_10_gram55_run32_eq (box29424_10_gram55_run64_eq))

def box29424_10_gram55 : Tree 12 := .close 80 0x916296b1928191b6b1a5ba73b763b392ba429281b261a370a398a298a198b496b196b165a984a0848493914396219421a970a47097409430832065b9a098b396a086a0829082a672a472b7629732913290329281b2619621862195219421632160213240a684a2846174978291329281528152613241874073408140714021408130842021748472706260428761836163408140714061746074847276427042
private theorem box29424_10_gram55_checked : box29424_10_gram55.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram55_run (by decide +kernel)

def box29424_10_gram47 : Tree 12 := .split 3 0x873081308320 2 4 (-119807692111997) box29424_10_gram48 box29424_10_gram55
private theorem box29424_10_gram47_checked : box29424_10_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram47_run box29424_10_gram47_left_eq box29424_10_gram47_right_eq box29424_10_gram48_checked box29424_10_gram55_checked

def box29424_10_gram37 : Tree 12 := .split 4 0x8760617476426042 0 8 (187359685151461) box29424_10_gram38 box29424_10_gram47
private theorem box29424_10_gram37_checked : box29424_10_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram37_run box29424_10_gram37_left_eq box29424_10_gram37_right_eq box29424_10_gram38_checked box29424_10_gram47_checked

def box29424_10_gram35 : Tree 12 := .split 0 0x0 2 4 (-137044384843830) box29424_10_gram36 box29424_10_gram37
theorem box29424_10_gram35_checked : box29424_10_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram35_run box29424_10_gram35_left_eq box29424_10_gram35_right_eq box29424_10_gram36_checked box29424_10_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

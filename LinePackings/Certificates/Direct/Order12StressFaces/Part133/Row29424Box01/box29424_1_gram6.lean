module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01.Bounds

/-! # Gram checks for row 29424 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_1_gram6_run : box29424_1_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_1_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_1_gram0_right

private def box29424_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram0_right 0 0 2 4 (-101355765683713) false).map Grid.toRows)
private def box29424_1_gram6_left : Option (Grid 12) := box29424_1_gram6_leftRows.map Grid.ofRows
private theorem box29424_1_gram6_left_eq : splitChild? row29424Orientation.signs box29424_1_gram0_right 0 0 2 4 (-101355765683713) false = box29424_1_gram6_left := by decide +kernel

private def box29424_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram0_right 0 0 2 4 (-101355765683713) true).map Grid.toRows)
private def box29424_1_gram6_right : Option (Grid 12) := box29424_1_gram6_rightRows.map Grid.ofRows
private theorem box29424_1_gram6_right_eq : splitChild? row29424Orientation.signs box29424_1_gram0_right 0 0 2 4 (-101355765683713) true = box29424_1_gram6_right := by decide +kernel

private def box29424_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240))).map Grid.toRows)
private def box29424_1_gram7_run0 : Option (Grid 12) := box29424_1_gram7_run0Rows.map Grid.ofRows
private theorem box29424_1_gram7_run0_eq : (box29424_1_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240)) = box29424_1_gram7_run0 := by decide +kernel

private theorem box29424_1_gram7_run : box29424_1_gram6_left.bind (run row29424Orientation.signs 3 0x602121743240) = box29424_1_gram7_run0 :=
  box29424_1_gram7_run0_eq

private def box29424_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram7_run0 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box29424_1_gram7_left : Option (Grid 12) := box29424_1_gram7_leftRows.map Grid.ofRows
private theorem box29424_1_gram7_left_eq : splitChild? row29424Orientation.signs box29424_1_gram7_run0 0 0 0 8 (158265958901298) false = box29424_1_gram7_left := by decide +kernel

private def box29424_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram7_run0 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box29424_1_gram7_right : Option (Grid 12) := box29424_1_gram7_rightRows.map Grid.ofRows
private theorem box29424_1_gram7_right_eq : splitChild? row29424Orientation.signs box29424_1_gram7_run0 0 0 0 8 (158265958901298) true = box29424_1_gram7_right := by decide +kernel

private def box29424_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram7_left.bind (run row29424Orientation.signs 2 0x87608420))).map Grid.toRows)
private def box29424_1_gram8_run0 : Option (Grid 12) := box29424_1_gram8_run0Rows.map Grid.ofRows
private theorem box29424_1_gram8_run0_eq : (box29424_1_gram7_left.bind (run row29424Orientation.signs 2 0x87608420)) = box29424_1_gram8_run0 := by decide +kernel

private theorem box29424_1_gram8_run : box29424_1_gram7_left.bind (run row29424Orientation.signs 2 0x87608420) = box29424_1_gram8_run0 :=
  box29424_1_gram8_run0_eq

private def box29424_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram8_run0 0 0 2 4 (-141999073785553) false).map Grid.toRows)
private def box29424_1_gram8_left : Option (Grid 12) := box29424_1_gram8_leftRows.map Grid.ofRows
private theorem box29424_1_gram8_left_eq : splitChild? row29424Orientation.signs box29424_1_gram8_run0 0 0 2 4 (-141999073785553) false = box29424_1_gram8_left := by decide +kernel

private def box29424_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram8_run0 0 0 2 4 (-141999073785553) true).map Grid.toRows)
private def box29424_1_gram8_right : Option (Grid 12) := box29424_1_gram8_rightRows.map Grid.ofRows
private theorem box29424_1_gram8_right_eq : splitChild? row29424Orientation.signs box29424_1_gram8_run0 0 0 2 4 (-141999073785553) true = box29424_1_gram8_right := by decide +kernel

private def box29424_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420))).map Grid.toRows)
private def box29424_1_gram9_run0 : Option (Grid 12) := box29424_1_gram9_run0Rows.map Grid.ofRows
private theorem box29424_1_gram9_run0_eq : (box29424_1_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420)) = box29424_1_gram9_run0 := by decide +kernel

private theorem box29424_1_gram9_run : box29424_1_gram8_left.bind (run row29424Orientation.signs 10 0x8074876484728762706276426042423121408420) = box29424_1_gram9_run0 :=
  box29424_1_gram9_run0_eq

def box29424_1_gram9 : Tree 12 := .close 10 0x8074876484728762706276426042423121408420
private theorem box29424_1_gram9_checked : box29424_1_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram9_run (by decide +kernel)

private def box29424_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram8_right.bind (run row29424Orientation.signs 15 0x908383407082847283728341874073408140708284728740812084727642))).map Grid.toRows)
private def box29424_1_gram10_run0 : Option (Grid 12) := box29424_1_gram10_run0Rows.map Grid.ofRows
private theorem box29424_1_gram10_run0_eq : (box29424_1_gram8_right.bind (run row29424Orientation.signs 15 0x908383407082847283728341874073408140708284728740812084727642)) = box29424_1_gram10_run0 := by decide +kernel

private theorem box29424_1_gram10_run : box29424_1_gram8_right.bind (run row29424Orientation.signs 15 0x908383407082847283728341874073408140708284728740812084727642) = box29424_1_gram10_run0 :=
  box29424_1_gram10_run0_eq

private def box29424_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram10_run0 0 0 0 8 (135135560875757) false).map Grid.toRows)
private def box29424_1_gram10_left : Option (Grid 12) := box29424_1_gram10_leftRows.map Grid.ofRows
private theorem box29424_1_gram10_left_eq : splitChild? row29424Orientation.signs box29424_1_gram10_run0 0 0 0 8 (135135560875757) false = box29424_1_gram10_left := by decide +kernel

private def box29424_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram10_run0 0 0 0 8 (135135560875757) true).map Grid.toRows)
private def box29424_1_gram10_right : Option (Grid 12) := box29424_1_gram10_rightRows.map Grid.ofRows
private theorem box29424_1_gram10_right_eq : splitChild? row29424Orientation.signs box29424_1_gram10_run0 0 0 0 8 (135135560875757) true = box29424_1_gram10_right := by decide +kernel

private def box29424_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram10_left.bind (run row29424Orientation.signs 32 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4a084a174a4708470a084a470a0827082a4715471754184708740a186a68461747082a67286727621847087407140a098a2879043708294808470874081408420))).map Grid.toRows)
private def box29424_1_gram11_run0 : Option (Grid 12) := box29424_1_gram11_run0Rows.map Grid.ofRows
private theorem box29424_1_gram11_run0_eq : (box29424_1_gram10_left.bind (run row29424Orientation.signs 32 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4a084a174a4708470a084a470a0827082a4715471754184708740a186a68461747082a67286727621847087407140a098a2879043708294808470874081408420)) = box29424_1_gram11_run0 := by decide +kernel

private def box29424_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram11_run0.bind (run row29424Orientation.signs 32 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4))).map Grid.toRows)
private def box29424_1_gram11_run32 : Option (Grid 12) := box29424_1_gram11_run32Rows.map Grid.ofRows
private theorem box29424_1_gram11_run32_eq : (box29424_1_gram11_run0.bind (run row29424Orientation.signs 32 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4)) = box29424_1_gram11_run32 := by decide +kernel

private def box29424_1_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram11_run32.bind (run row29424Orientation.signs 7 0x408787a584a585a45481a4708540))).map Grid.toRows)
private def box29424_1_gram11_run64 : Option (Grid 12) := box29424_1_gram11_run64Rows.map Grid.ofRows
private theorem box29424_1_gram11_run64_eq : (box29424_1_gram11_run32.bind (run row29424Orientation.signs 7 0x408787a584a585a45481a4708540)) = box29424_1_gram11_run64 := by decide +kernel

private theorem box29424_1_gram11_run : box29424_1_gram10_left.bind (run row29424Orientation.signs 71 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4a084a174a4708470a084a470a0827082a4715471754184708740a186a68461747082a67286727621847087407140a098a2879043708294808470874081408420) = box29424_1_gram11_run64 :=
  run_from_eq row29424Orientation.signs 32 39 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4a084a174a4708470a084a470a0827082a4715471754184708740a186a68461747082a67286727621847087407140a098a2879043708294808470874081408420 box29424_1_gram11_run0_eq (run_from_eq row29424Orientation.signs 32 7 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4 box29424_1_gram11_run32_eq (box29424_1_gram11_run64_eq))

def box29424_1_gram11 : Tree 12 := .close 71 0x408787a584a585a45481a470854075408140541075a885a450a4a084a054a470a0545471a051a470714075a885a750a4a084a0517541a470854050a4a084a17470825471a051a4708740714050a4a084a174a4708470a084a470a0827082a4715471754184708740a186a68461747082a67286727621847087407140a098a2879043708294808470874081408420
private theorem box29424_1_gram11_checked : box29424_1_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram11_run (by decide +kernel)

private def box29424_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram10_right.bind (run row29424Orientation.signs 7 0x2174a47154717541327071407082))).map Grid.toRows)
private def box29424_1_gram12_run0 : Option (Grid 12) := box29424_1_gram12_run0Rows.map Grid.ofRows
private theorem box29424_1_gram12_run0_eq : (box29424_1_gram10_right.bind (run row29424Orientation.signs 7 0x2174a47154717541327071407082)) = box29424_1_gram12_run0 := by decide +kernel

private theorem box29424_1_gram12_run : box29424_1_gram10_right.bind (run row29424Orientation.signs 7 0x2174a47154717541327071407082) = box29424_1_gram12_run0 :=
  box29424_1_gram12_run0_eq

private def box29424_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram12_run0 0 0 2 4 (-121677419734633) false).map Grid.toRows)
private def box29424_1_gram12_left : Option (Grid 12) := box29424_1_gram12_leftRows.map Grid.ofRows
private theorem box29424_1_gram12_left_eq : splitChild? row29424Orientation.signs box29424_1_gram12_run0 0 0 2 4 (-121677419734633) false = box29424_1_gram12_left := by decide +kernel

private def box29424_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram12_run0 0 0 2 4 (-121677419734633) true).map Grid.toRows)
private def box29424_1_gram12_right : Option (Grid 12) := box29424_1_gram12_rightRows.map Grid.ofRows
private theorem box29424_1_gram12_right_eq : splitChild? row29424Orientation.signs box29424_1_gram12_run0 0 0 2 4 (-121677419734633) true = box29424_1_gram12_right := by decide +kernel

private def box29424_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram12_left.bind (run row29424Orientation.signs 32 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a6716571b261a92176219421874083407340634081408320a287a186b165a68465846084a67461742174867284727162764260429132928152418740324081408420))).map Grid.toRows)
private def box29424_1_gram13_run0 : Option (Grid 12) := box29424_1_gram13_run0Rows.map Grid.ofRows
private theorem box29424_1_gram13_run0_eq : (box29424_1_gram12_left.bind (run row29424Orientation.signs 32 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a6716571b261a92176219421874083407340634081408320a287a186b165a68465846084a67461742174867284727162764260429132928152418740324081408420)) = box29424_1_gram13_run0 := by decide +kernel

private def box29424_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram13_run0.bind (run row29424Orientation.signs 32 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a671))).map Grid.toRows)
private def box29424_1_gram13_run32 : Option (Grid 12) := box29424_1_gram13_run32Rows.map Grid.ofRows
private theorem box29424_1_gram13_run32_eq : (box29424_1_gram13_run0.bind (run row29424Orientation.signs 32 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a671)) = box29424_1_gram13_run32 := by decide +kernel

private def box29424_1_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram13_run32.bind (run row29424Orientation.signs 8 0x71656574617476b375b365b3b7a375a3))).map Grid.toRows)
private def box29424_1_gram13_run64 : Option (Grid 12) := box29424_1_gram13_run64Rows.map Grid.ofRows
private theorem box29424_1_gram13_run64_eq : (box29424_1_gram13_run32.bind (run row29424Orientation.signs 8 0x71656574617476b375b365b3b7a375a3)) = box29424_1_gram13_run64 := by decide +kernel

private theorem box29424_1_gram13_run : box29424_1_gram12_left.bind (run row29424Orientation.signs 72 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a6716571b261a92176219421874083407340634081408320a287a186b165a68465846084a67461742174867284727162764260429132928152418740324081408420) = box29424_1_gram13_run64 :=
  run_from_eq row29424Orientation.signs 32 40 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a6716571b261a92176219421874083407340634081408320a287a186b165a68465846084a67461742174867284727162764260429132928152418740324081408420 box29424_1_gram13_run0_eq (run_from_eq row29424Orientation.signs 32 8 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a671 box29424_1_gram13_run32_eq (box29424_1_gram13_run64_eq))

def box29424_1_gram13 : Tree 12 := .close 72 0x71656574617476b375b365b3b7a375a3ba63ba53b753b392b762a352753252b1b2919281b2615261a37065b9a398a098a087b396a386b165527395439043b192a0729132b2919681658194819281a6716571b261a92176219421874083407340634081408320a287a186b165a68465846084a67461742174867284727162764260429132928152418740324081408420
private theorem box29424_1_gram13_checked : box29424_1_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram13_run (by decide +kernel)

private def box29424_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram12_right.bind (run row29424Orientation.signs 32 0xb15252818561b2615261812085a7b16575b365b3b763b392b192b762873291329281b261b3216321213081203210b165658461747642913292813240814021408420))).map Grid.toRows)
private def box29424_1_gram14_run0 : Option (Grid 12) := box29424_1_gram14_run0Rows.map Grid.ofRows
private theorem box29424_1_gram14_run0_eq : (box29424_1_gram12_right.bind (run row29424Orientation.signs 32 0xb15252818561b2615261812085a7b16575b365b3b763b392b192b762873291329281b261b3216321213081203210b165658461747642913292813240814021408420)) = box29424_1_gram14_run0 := by decide +kernel

private def box29424_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram14_run0.bind (run row29424Orientation.signs 1 0xb152))).map Grid.toRows)
private def box29424_1_gram14_run32 : Option (Grid 12) := box29424_1_gram14_run32Rows.map Grid.ofRows
private theorem box29424_1_gram14_run32_eq : (box29424_1_gram14_run0.bind (run row29424Orientation.signs 1 0xb152)) = box29424_1_gram14_run32 := by decide +kernel

private theorem box29424_1_gram14_run : box29424_1_gram12_right.bind (run row29424Orientation.signs 33 0xb15252818561b2615261812085a7b16575b365b3b763b392b192b762873291329281b261b3216321213081203210b165658461747642913292813240814021408420) = box29424_1_gram14_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0xb15252818561b2615261812085a7b16575b365b3b763b392b192b762873291329281b261b3216321213081203210b165658461747642913292813240814021408420 box29424_1_gram14_run0_eq (box29424_1_gram14_run32_eq)

def box29424_1_gram14 : Tree 12 := .close 33 0xb15252818561b2615261812085a7b16575b365b3b763b392b192b762873291329281b261b3216321213081203210b165658461747642913292813240814021408420
private theorem box29424_1_gram14_checked : box29424_1_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram14_run (by decide +kernel)

def box29424_1_gram12 : Tree 12 := .split 7 0x2174a47154717541327071407082 2 4 (-121677419734633) box29424_1_gram13 box29424_1_gram14
private theorem box29424_1_gram12_checked : box29424_1_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram12_run box29424_1_gram12_left_eq box29424_1_gram12_right_eq box29424_1_gram13_checked box29424_1_gram14_checked

def box29424_1_gram10 : Tree 12 := .split 15 0x908383407082847283728341874073408140708284728740812084727642 0 8 (135135560875757) box29424_1_gram11 box29424_1_gram12
private theorem box29424_1_gram10_checked : box29424_1_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram10_run box29424_1_gram10_left_eq box29424_1_gram10_right_eq box29424_1_gram11_checked box29424_1_gram12_checked

def box29424_1_gram8 : Tree 12 := .split 2 0x87608420 2 4 (-141999073785553) box29424_1_gram9 box29424_1_gram10
private theorem box29424_1_gram8_checked : box29424_1_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram8_run box29424_1_gram8_left_eq box29424_1_gram8_right_eq box29424_1_gram9_checked box29424_1_gram10_checked

private theorem box29424_1_gram15_run : box29424_1_gram7_right.bind (run row29424Orientation.signs 0 0x0) = box29424_1_gram7_right :=
  run_from_zero row29424Orientation.signs 0 box29424_1_gram7_right

private def box29424_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram7_right 0 0 2 4 (-141999073785553) false).map Grid.toRows)
private def box29424_1_gram15_left : Option (Grid 12) := box29424_1_gram15_leftRows.map Grid.ofRows
private theorem box29424_1_gram15_left_eq : splitChild? row29424Orientation.signs box29424_1_gram7_right 0 0 2 4 (-141999073785553) false = box29424_1_gram15_left := by decide +kernel

private def box29424_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram7_right 0 0 2 4 (-141999073785553) true).map Grid.toRows)
private def box29424_1_gram15_right : Option (Grid 12) := box29424_1_gram15_rightRows.map Grid.ofRows
private theorem box29424_1_gram15_right_eq : splitChild? row29424Orientation.signs box29424_1_gram7_right 0 0 2 4 (-141999073785553) true = box29424_1_gram15_right := by decide +kernel

private def box29424_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram15_left.bind (run row29424Orientation.signs 32 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a2872174847260727162706287427642604291329281976152619731423173408140714081308320321061742174876484728372876271627062764260424231324021408420))).map Grid.toRows)
private def box29424_1_gram16_run0 : Option (Grid 12) := box29424_1_gram16_run0Rows.map Grid.ofRows
private theorem box29424_1_gram16_run0_eq : (box29424_1_gram15_left.bind (run row29424Orientation.signs 32 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a2872174847260727162706287427642604291329281976152619731423173408140714081308320321061742174876484728372876271627062764260424231324021408420)) = box29424_1_gram16_run0 := by decide +kernel

private def box29424_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram16_run0.bind (run row29424Orientation.signs 32 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a28721748472))).map Grid.toRows)
private def box29424_1_gram16_run32 : Option (Grid 12) := box29424_1_gram16_run32Rows.map Grid.ofRows
private theorem box29424_1_gram16_run32_eq : (box29424_1_gram16_run0.bind (run row29424Orientation.signs 32 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a28721748472)) = box29424_1_gram16_run32 := by decide +kernel

private def box29424_1_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram16_run32.bind (run row29424Orientation.signs 21 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b16561742174))).map Grid.toRows)
private def box29424_1_gram16_run64 : Option (Grid 12) := box29424_1_gram16_run64Rows.map Grid.ofRows
private theorem box29424_1_gram16_run64_eq : (box29424_1_gram16_run32.bind (run row29424Orientation.signs 21 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b16561742174)) = box29424_1_gram16_run64 := by decide +kernel

private theorem box29424_1_gram16_run : box29424_1_gram15_left.bind (run row29424Orientation.signs 85 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a2872174847260727162706287427642604291329281976152619731423173408140714081308320321061742174876484728372876271627062764260424231324021408420) = box29424_1_gram16_run64 :=
  run_from_eq row29424Orientation.signs 32 53 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a2872174847260727162706287427642604291329281976152619731423173408140714081308320321061742174876484728372876271627062764260424231324021408420 box29424_1_gram16_run0_eq (run_from_eq row29424Orientation.signs 32 21 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a28721748472 box29424_1_gram16_run32_eq (box29424_1_gram16_run64_eq))

def box29424_1_gram16 : Tree 12 := .close 85 0x21b5528452a3a273a392a3828472b162b29192815471b26175414231a921a398a297a287b165617421748364a982978297328732913292816321734063408140714084203210617421748392706276428042604291326581928142318621814071403210a2872174847260727162706287427642604291329281976152619731423173408140714081308320321061742174876484728372876271627062764260424231324021408420
private theorem box29424_1_gram16_checked : box29424_1_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram16_run (by decide +kernel)

private def box29424_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram15_right.bind (run row29424Orientation.signs 2 0x60747642))).map Grid.toRows)
private def box29424_1_gram17_run0 : Option (Grid 12) := box29424_1_gram17_run0Rows.map Grid.ofRows
private theorem box29424_1_gram17_run0_eq : (box29424_1_gram15_right.bind (run row29424Orientation.signs 2 0x60747642)) = box29424_1_gram17_run0 := by decide +kernel

private theorem box29424_1_gram17_run : box29424_1_gram15_right.bind (run row29424Orientation.signs 2 0x60747642) = box29424_1_gram17_run0 :=
  box29424_1_gram17_run0_eq

private def box29424_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram17_run0 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29424_1_gram17_left : Option (Grid 12) := box29424_1_gram17_leftRows.map Grid.ofRows
private theorem box29424_1_gram17_left_eq : splitChild? row29424Orientation.signs box29424_1_gram17_run0 0 0 0 8 (181396356926838) false = box29424_1_gram17_left := by decide +kernel

private def box29424_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram17_run0 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29424_1_gram17_right : Option (Grid 12) := box29424_1_gram17_rightRows.map Grid.ofRows
private theorem box29424_1_gram17_right_eq : splitChild? row29424Orientation.signs box29424_1_gram17_run0 0 0 0 8 (181396356926838) true = box29424_1_gram17_right := by decide +kernel

private def box29424_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram17_left.bind (run row29424Orientation.signs 32 0x6174217471408430708283408730b16570826581837073408140873070828472834173408140873081307082847283418740734081407082847287408472876081308420))).map Grid.toRows)
private def box29424_1_gram18_run0 : Option (Grid 12) := box29424_1_gram18_run0Rows.map Grid.ofRows
private theorem box29424_1_gram18_run0_eq : (box29424_1_gram17_left.bind (run row29424Orientation.signs 32 0x6174217471408430708283408730b16570826581837073408140873070828472834173408140873081307082847283418740734081407082847287408472876081308420)) = box29424_1_gram18_run0 := by decide +kernel

private def box29424_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram18_run0.bind (run row29424Orientation.signs 2 0x61742174))).map Grid.toRows)
private def box29424_1_gram18_run32 : Option (Grid 12) := box29424_1_gram18_run32Rows.map Grid.ofRows
private theorem box29424_1_gram18_run32_eq : (box29424_1_gram18_run0.bind (run row29424Orientation.signs 2 0x61742174)) = box29424_1_gram18_run32 := by decide +kernel

private theorem box29424_1_gram18_run : box29424_1_gram17_left.bind (run row29424Orientation.signs 34 0x6174217471408430708283408730b16570826581837073408140873070828472834173408140873081307082847283418740734081407082847287408472876081308420) = box29424_1_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0x6174217471408430708283408730b16570826581837073408140873070828472834173408140873081307082847283418740734081407082847287408472876081308420 box29424_1_gram18_run0_eq (box29424_1_gram18_run32_eq)

private def box29424_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram18_run32 0 0 2 4 (-121677419734633) false).map Grid.toRows)
private def box29424_1_gram18_left : Option (Grid 12) := box29424_1_gram18_leftRows.map Grid.ofRows
private theorem box29424_1_gram18_left_eq : splitChild? row29424Orientation.signs box29424_1_gram18_run32 0 0 2 4 (-121677419734633) false = box29424_1_gram18_left := by decide +kernel

private def box29424_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram18_run32 0 0 2 4 (-121677419734633) true).map Grid.toRows)
private def box29424_1_gram18_right : Option (Grid 12) := box29424_1_gram18_rightRows.map Grid.ofRows
private theorem box29424_1_gram18_right_eq : splitChild? row29424Orientation.signs box29424_1_gram18_run32 0 0 2 4 (-121677419734633) true = box29424_1_gram18_right := by decide +kernel

private def box29424_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram18_left.bind (run row29424Orientation.signs 32 0x75a885a787a5856175618621874085a775b365b3b392b76265b1b2919281b751b32163216340b19291329281b2617541814061742174607484727162764291329281874032408420))).map Grid.toRows)
private def box29424_1_gram19_run0 : Option (Grid 12) := box29424_1_gram19_run0Rows.map Grid.ofRows
private theorem box29424_1_gram19_run0_eq : (box29424_1_gram18_left.bind (run row29424Orientation.signs 32 0x75a885a787a5856175618621874085a775b365b3b392b76265b1b2919281b751b32163216340b19291329281b2617541814061742174607484727162764291329281874032408420)) = box29424_1_gram19_run0 := by decide +kernel

private def box29424_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram19_run0.bind (run row29424Orientation.signs 4 0x75a885a787a58561))).map Grid.toRows)
private def box29424_1_gram19_run32 : Option (Grid 12) := box29424_1_gram19_run32Rows.map Grid.ofRows
private theorem box29424_1_gram19_run32_eq : (box29424_1_gram19_run0.bind (run row29424Orientation.signs 4 0x75a885a787a58561)) = box29424_1_gram19_run32 := by decide +kernel

private theorem box29424_1_gram19_run : box29424_1_gram18_left.bind (run row29424Orientation.signs 36 0x75a885a787a5856175618621874085a775b365b3b392b76265b1b2919281b751b32163216340b19291329281b2617541814061742174607484727162764291329281874032408420) = box29424_1_gram19_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x75a885a787a5856175618621874085a775b365b3b392b76265b1b2919281b751b32163216340b19291329281b2617541814061742174607484727162764291329281874032408420 box29424_1_gram19_run0_eq (box29424_1_gram19_run32_eq)

def box29424_1_gram19 : Tree 12 := .close 36 0x75a885a787a5856175618621874085a775b365b3b392b76265b1b2919281b751b32163216340b19291329281b2617541814061742174607484727162764291329281874032408420
private theorem box29424_1_gram19_checked : box29424_1_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram19_run (by decide +kernel)

private def box29424_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram18_right.bind (run row29424Orientation.signs 32 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a6729732913290329281b2618621b32163216021734032407140843081303210b1656584a2846174b192978270627642604291329281b2613241602187408340814021408420))).map Grid.toRows)
private def box29424_1_gram20_run0 : Option (Grid 12) := box29424_1_gram20_run0Rows.map Grid.ofRows
private theorem box29424_1_gram20_run0_eq : (box29424_1_gram18_right.bind (run row29424Orientation.signs 32 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a6729732913290329281b2618621b32163216021734032407140843081303210b1656584a2846174b192978270627642604291329281b2613241602187408340814021408420)) = box29424_1_gram20_run0 := by decide +kernel

private def box29424_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram20_run0.bind (run row29424Orientation.signs 16 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a67297329132))).map Grid.toRows)
private def box29424_1_gram20_run32 : Option (Grid 12) := box29424_1_gram20_run32Rows.map Grid.ofRows
private theorem box29424_1_gram20_run32_eq : (box29424_1_gram20_run0.bind (run row29424Orientation.signs 16 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a67297329132)) = box29424_1_gram20_run32 := by decide +kernel

private theorem box29424_1_gram20_run : box29424_1_gram18_right.bind (run row29424Orientation.signs 48 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a6729732913290329281b2618621b32163216021734032407140843081303210b1656584a2846174b192978270627642604291329281b2613241602187408340814021408420) = box29424_1_gram20_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a6729732913290329281b2618621b32163216021734032407140843081303210b1656584a2846174b192978270627642604291329281b2613241602187408340814021408420 box29424_1_gram20_run0_eq (box29424_1_gram20_run32_eq)

def box29424_1_gram20 : Tree 12 := .close 48 0xa651a670a198a098a186a086a684617465b3b392a0829082a972a6729732913290329281b2618621b32163216021734032407140843081303210b1656584a2846174b192978270627642604291329281b2613241602187408340814021408420
private theorem box29424_1_gram20_checked : box29424_1_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram20_run (by decide +kernel)

def box29424_1_gram18 : Tree 12 := .split 34 0x6174217471408430708283408730b16570826581837073408140873070828472834173408140873081307082847283418740734081407082847287408472876081308420 2 4 (-121677419734633) box29424_1_gram19 box29424_1_gram20
private theorem box29424_1_gram18_checked : box29424_1_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram18_run box29424_1_gram18_left_eq box29424_1_gram18_right_eq box29424_1_gram19_checked box29424_1_gram20_checked

private def box29424_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320))).map Grid.toRows)
private def box29424_1_gram21_run0 : Option (Grid 12) := box29424_1_gram21_run0Rows.map Grid.ofRows
private theorem box29424_1_gram21_run0_eq : (box29424_1_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320)) = box29424_1_gram21_run0 := by decide +kernel

private theorem box29424_1_gram21_run : box29424_1_gram17_right.bind (run row29424Orientation.signs 4 0x8472873081308320) = box29424_1_gram21_run0 :=
  box29424_1_gram21_run0_eq

private def box29424_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram21_run0 0 0 2 4 (-121677419734633) false).map Grid.toRows)
private def box29424_1_gram21_left : Option (Grid 12) := box29424_1_gram21_leftRows.map Grid.ofRows
private theorem box29424_1_gram21_left_eq : splitChild? row29424Orientation.signs box29424_1_gram21_run0 0 0 2 4 (-121677419734633) false = box29424_1_gram21_left := by decide +kernel

private def box29424_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram21_run0 0 0 2 4 (-121677419734633) true).map Grid.toRows)
private def box29424_1_gram21_right : Option (Grid 12) := box29424_1_gram21_rightRows.map Grid.ofRows
private theorem box29424_1_gram21_right_eq : splitChild? row29424Orientation.signs box29424_1_gram21_run0 0 0 2 4 (-121677419734633) true = box29424_1_gram21_right := by decide +kernel

private def box29424_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram21_left.bind (run row29424Orientation.signs 22 0xb165617421747140847270629132658192818761834181408130217460748472837271627642874032408420))).map Grid.toRows)
private def box29424_1_gram22_run0 : Option (Grid 12) := box29424_1_gram22_run0Rows.map Grid.ofRows
private theorem box29424_1_gram22_run0_eq : (box29424_1_gram21_left.bind (run row29424Orientation.signs 22 0xb165617421747140847270629132658192818761834181408130217460748472837271627642874032408420)) = box29424_1_gram22_run0 := by decide +kernel

private theorem box29424_1_gram22_run : box29424_1_gram21_left.bind (run row29424Orientation.signs 22 0xb165617421747140847270629132658192818761834181408130217460748472837271627642874032408420) = box29424_1_gram22_run0 :=
  box29424_1_gram22_run0_eq

private def box29424_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram22_run0 0 0 0 8 (192961555939608) false).map Grid.toRows)
private def box29424_1_gram22_left : Option (Grid 12) := box29424_1_gram22_leftRows.map Grid.ofRows
private theorem box29424_1_gram22_left_eq : splitChild? row29424Orientation.signs box29424_1_gram22_run0 0 0 0 8 (192961555939608) false = box29424_1_gram22_left := by decide +kernel

private def box29424_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram22_run0 0 0 0 8 (192961555939608) true).map Grid.toRows)
private def box29424_1_gram22_right : Option (Grid 12) := box29424_1_gram22_rightRows.map Grid.ofRows
private theorem box29424_1_gram22_right_eq : splitChild? row29424Orientation.signs box29424_1_gram22_run0 0 0 0 8 (192961555939608) true = box29424_1_gram22_right := by decide +kernel

private def box29424_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram22_left.bind (run row29424Orientation.signs 32 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761b261b75186218130b1658392b192913265b1b2919281b261b32161742174b1929132b2919281b261754173417140b1657082913265b132808740834081408130))).map Grid.toRows)
private def box29424_1_gram23_run0 : Option (Grid 12) := box29424_1_gram23_run0Rows.map Grid.ofRows
private theorem box29424_1_gram23_run0_eq : (box29424_1_gram22_left.bind (run row29424Orientation.signs 32 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761b261b75186218130b1658392b192913265b1b2919281b261b32161742174b1929132b2919281b261754173417140b1657082913265b132808740834081408130)) = box29424_1_gram23_run0 := by decide +kernel

private def box29424_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram23_run0.bind (run row29424Orientation.signs 19 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761))).map Grid.toRows)
private def box29424_1_gram23_run32 : Option (Grid 12) := box29424_1_gram23_run32Rows.map Grid.ofRows
private theorem box29424_1_gram23_run32_eq : (box29424_1_gram23_run0.bind (run row29424Orientation.signs 19 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761)) = box29424_1_gram23_run32 := by decide +kernel

private theorem box29424_1_gram23_run : box29424_1_gram22_left.bind (run row29424Orientation.signs 51 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761b261b75186218130b1658392b192913265b1b2919281b261b32161742174b1929132b2919281b261754173417140b1657082913265b132808740834081408130) = box29424_1_gram23_run32 :=
  run_from_eq row29424Orientation.signs 32 19 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761b261b75186218130b1658392b192913265b1b2919281b261b32161742174b1929132b2919281b261754173417140b1657082913265b132808740834081408130 box29424_1_gram23_run0_eq (box29424_1_gram23_run32_eq)

def box29424_1_gram23 : Tree 12 := .close 51 0x75a885a787a575b3b753b392b762b2918561b26185a7b16575b3b392b76265b1b29192818761b261b75186218130b1658392b192913265b1b2919281b261b32161742174b1929132b2919281b261754173417140b1657082913265b132808740834081408130
private theorem box29424_1_gram23_checked : box29424_1_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram23_run (by decide +kernel)

private def box29424_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram22_right.bind (run row29424Orientation.signs 32 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2613298b1659043b1929082913265b1b29194819281b26183408140843081308420))).map Grid.toRows)
private def box29424_1_gram24_run0 : Option (Grid 12) := box29424_1_gram24_run0Rows.map Grid.ofRows
private theorem box29424_1_gram24_run0_eq : (box29424_1_gram22_right.bind (run row29424Orientation.signs 32 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2613298b1659043b1929082913265b1b29194819281b26183408140843081308420)) = box29424_1_gram24_run0 := by decide +kernel

private def box29424_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram24_run0.bind (run row29424Orientation.signs 32 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b261))).map Grid.toRows)
private def box29424_1_gram24_run32 : Option (Grid 12) := box29424_1_gram24_run32Rows.map Grid.ofRows
private theorem box29424_1_gram24_run32_eq : (box29424_1_gram24_run0.bind (run row29424Orientation.signs 32 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b261)) = box29424_1_gram24_run32 := by decide +kernel

private def box29424_1_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram24_run32.bind (run row29424Orientation.signs 31 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392))).map Grid.toRows)
private def box29424_1_gram24_run64 : Option (Grid 12) := box29424_1_gram24_run64Rows.map Grid.ofRows
private theorem box29424_1_gram24_run64_eq : (box29424_1_gram24_run32.bind (run row29424Orientation.signs 31 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392)) = box29424_1_gram24_run64 := by decide +kernel

private theorem box29424_1_gram24_run : box29424_1_gram22_right.bind (run row29424Orientation.signs 95 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2613298b1659043b1929082913265b1b29194819281b26183408140843081308420) = box29424_1_gram24_run64 :=
  run_from_eq row29424Orientation.signs 32 63 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2613298b1659043b1929082913265b1b29194819281b26183408140843081308420 box29424_1_gram24_run0_eq (run_from_eq row29424Orientation.signs 32 31 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b261 box29424_1_gram24_run32_eq (box29424_1_gram24_run64_eq))

private def box29424_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram24_run64 0 0 2 4 (-131838246760093) false).map Grid.toRows)
private def box29424_1_gram24_left : Option (Grid 12) := box29424_1_gram24_leftRows.map Grid.ofRows
private theorem box29424_1_gram24_left_eq : splitChild? row29424Orientation.signs box29424_1_gram24_run64 0 0 2 4 (-131838246760093) false = box29424_1_gram24_left := by decide +kernel

private def box29424_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram24_run64 0 0 2 4 (-131838246760093) true).map Grid.toRows)
private def box29424_1_gram24_right : Option (Grid 12) := box29424_1_gram24_rightRows.map Grid.ofRows
private theorem box29424_1_gram24_right_eq : splitChild? row29424Orientation.signs box29424_1_gram24_run64 0 0 2 4 (-131838246760093) true = box29424_1_gram24_right := by decide +kernel

private def box29424_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram24_left.bind (run row29424Orientation.signs 32 0x87a585b375b3b753b392b7628742b891b2919281b861b261862153218430813085a76174217475b352b35273b3928392b76271628742764275329132b7513240))).map Grid.toRows)
private def box29424_1_gram25_run0 : Option (Grid 12) := box29424_1_gram25_run0Rows.map Grid.ofRows
private theorem box29424_1_gram25_run0_eq : (box29424_1_gram24_left.bind (run row29424Orientation.signs 32 0x87a585b375b3b753b392b7628742b891b2919281b861b261862153218430813085a76174217475b352b35273b3928392b76271628742764275329132b7513240)) = box29424_1_gram25_run0 := by decide +kernel

private theorem box29424_1_gram25_run : box29424_1_gram24_left.bind (run row29424Orientation.signs 32 0x87a585b375b3b753b392b7628742b891b2919281b861b261862153218430813085a76174217475b352b35273b3928392b76271628742764275329132b7513240) = box29424_1_gram25_run0 :=
  box29424_1_gram25_run0_eq

def box29424_1_gram25 : Tree 12 := .close 32 0x87a585b375b3b753b392b7628742b891b2919281b861b261862153218430813085a76174217475b352b35273b3928392b76271628742764275329132b7513240
private theorem box29424_1_gram25_checked : box29424_1_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_1_gram25_run (by decide +kernel)

private def box29424_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram24_right.bind (run row29424Orientation.signs 10 0x8093809290829042903292813241834021408420))).map Grid.toRows)
private def box29424_1_gram26_run0 : Option (Grid 12) := box29424_1_gram26_run0Rows.map Grid.ofRows
private theorem box29424_1_gram26_run0_eq : (box29424_1_gram24_right.bind (run row29424Orientation.signs 10 0x8093809290829042903292813241834021408420)) = box29424_1_gram26_run0 := by decide +kernel

private theorem box29424_1_gram26_run : box29424_1_gram24_right.bind (run row29424Orientation.signs 10 0x8093809290829042903292813241834021408420) = box29424_1_gram26_run0 :=
  box29424_1_gram26_run0_eq

def box29424_1_gram26 : Tree 12 := .close 10 0x8093809290829042903292813241834021408420
private theorem box29424_1_gram26_checked : box29424_1_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram26_run (by decide +kernel)

def box29424_1_gram24 : Tree 12 := .split 95 0x52b3b392b291b2619430b165b192753265b1b261b165b19265b1b291b261b165b19265b1b291b2615261b321b165b19265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2618130b1658392b19265b1b2919281b261814084308130b1658392b192913265b1b2919281b2618130b1658392b192913265b1b2919281b261b165b192913265b1b2919281b2613298b1659043b1929082913265b1b29194819281b26183408140843081308420 2 4 (-131838246760093) box29424_1_gram25 box29424_1_gram26
private theorem box29424_1_gram24_checked : box29424_1_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram24_run box29424_1_gram24_left_eq box29424_1_gram24_right_eq box29424_1_gram25_checked box29424_1_gram26_checked

def box29424_1_gram22 : Tree 12 := .split 22 0xb165617421747140847270629132658192818761834181408130217460748472837271627642874032408420 0 8 (192961555939608) box29424_1_gram23 box29424_1_gram24
private theorem box29424_1_gram22_checked : box29424_1_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram22_run box29424_1_gram22_left_eq box29424_1_gram22_right_eq box29424_1_gram23_checked box29424_1_gram24_checked

private def box29424_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram21_right.bind (run row29424Orientation.signs 12 0x908290429240943090439082903294819281814021408420))).map Grid.toRows)
private def box29424_1_gram27_run0 : Option (Grid 12) := box29424_1_gram27_run0Rows.map Grid.ofRows
private theorem box29424_1_gram27_run0_eq : (box29424_1_gram21_right.bind (run row29424Orientation.signs 12 0x908290429240943090439082903294819281814021408420)) = box29424_1_gram27_run0 := by decide +kernel

private theorem box29424_1_gram27_run : box29424_1_gram21_right.bind (run row29424Orientation.signs 12 0x908290429240943090439082903294819281814021408420) = box29424_1_gram27_run0 :=
  box29424_1_gram27_run0_eq

def box29424_1_gram27 : Tree 12 := .close 12 0x908290429240943090439082903294819281814021408420
private theorem box29424_1_gram27_checked : box29424_1_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram27_run (by decide +kernel)

def box29424_1_gram21 : Tree 12 := .split 4 0x8472873081308320 2 4 (-121677419734633) box29424_1_gram22 box29424_1_gram27
private theorem box29424_1_gram21_checked : box29424_1_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram21_run box29424_1_gram21_left_eq box29424_1_gram21_right_eq box29424_1_gram22_checked box29424_1_gram27_checked

def box29424_1_gram17 : Tree 12 := .split 2 0x60747642 0 8 (181396356926838) box29424_1_gram18 box29424_1_gram21
private theorem box29424_1_gram17_checked : box29424_1_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram17_run box29424_1_gram17_left_eq box29424_1_gram17_right_eq box29424_1_gram18_checked box29424_1_gram21_checked

def box29424_1_gram15 : Tree 12 := .split 0 0x0 2 4 (-141999073785553) box29424_1_gram16 box29424_1_gram17
private theorem box29424_1_gram15_checked : box29424_1_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram15_run box29424_1_gram15_left_eq box29424_1_gram15_right_eq box29424_1_gram16_checked box29424_1_gram17_checked

def box29424_1_gram7 : Tree 12 := .split 3 0x602121743240 0 8 (158265958901298) box29424_1_gram8 box29424_1_gram15
private theorem box29424_1_gram7_checked : box29424_1_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box29424_1_gram7_run box29424_1_gram7_left_eq box29424_1_gram7_right_eq box29424_1_gram8_checked box29424_1_gram15_checked

private def box29424_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_gram6_right.bind (run row29424Orientation.signs 15 0x312032404230321032414231214032102170714070626031617460747642))).map Grid.toRows)
private def box29424_1_gram28_run0 : Option (Grid 12) := box29424_1_gram28_run0Rows.map Grid.ofRows
private theorem box29424_1_gram28_run0_eq : (box29424_1_gram6_right.bind (run row29424Orientation.signs 15 0x312032404230321032414231214032102170714070626031617460747642)) = box29424_1_gram28_run0 := by decide +kernel

private theorem box29424_1_gram28_run : box29424_1_gram6_right.bind (run row29424Orientation.signs 15 0x312032404230321032414231214032102170714070626031617460747642) = box29424_1_gram28_run0 :=
  box29424_1_gram28_run0_eq

def box29424_1_gram28 : Tree 12 := .close 15 0x312032404230321032414231214032102170714070626031617460747642
private theorem box29424_1_gram28_checked : box29424_1_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_1_gram28_run (by decide +kernel)

def box29424_1_gram6 : Tree 12 := .split 0 0x0 2 4 (-101355765683713) box29424_1_gram7 box29424_1_gram28
theorem box29424_1_gram6_checked : box29424_1_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_1_gram6_run box29424_1_gram6_left_eq box29424_1_gram6_right_eq box29424_1_gram7_checked box29424_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

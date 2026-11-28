module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box1373_11_start : Option (Grid 12) := box1373_11_startRows.map Grid.ofRows
private theorem box1373_11_start_eq : (some (angleStart row1373Pattern row1373Cuts (207851678114774, 208221114021707))) = box1373_11_start := by decide +kernel

private def box1373_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_start.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5a8659384318461839143658284313180))).map Grid.toRows)
private def box1373_11_gram0_run0 : Option (Grid 12) := box1373_11_gram0_run0Rows.map Grid.ofRows
private theorem box1373_11_gram0_run0_eq : (box1373_11_start.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5a8659384318461839143658284313180)) = box1373_11_gram0_run0 := by decide +kernel

private def box1373_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_run0.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5))).map Grid.toRows)
private def box1373_11_gram0_run8 : Option (Grid 12) := box1373_11_gram0_run8Rows.map Grid.ofRows
private theorem box1373_11_gram0_run8_eq : (box1373_11_gram0_run0.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5)) = box1373_11_gram0_run8 := by decide +kernel

private def box1373_11_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_run8.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265))).map Grid.toRows)
private def box1373_11_gram0_run16 : Option (Grid 12) := box1373_11_gram0_run16Rows.map Grid.ofRows
private theorem box1373_11_gram0_run16_eq : (box1373_11_gram0_run8.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265)) = box1373_11_gram0_run16 := by decide +kernel

private def box1373_11_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_run16.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a9))).map Grid.toRows)
private def box1373_11_gram0_run24 : Option (Grid 12) := box1373_11_gram0_run24Rows.map Grid.ofRows
private theorem box1373_11_gram0_run24_eq : (box1373_11_gram0_run16.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a9)) = box1373_11_gram0_run24 := by decide +kernel

private def box1373_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_run24.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a194918431846084))).map Grid.toRows)
private def box1373_11_gram0_run32 : Option (Grid 12) := box1373_11_gram0_run32Rows.map Grid.ofRows
private theorem box1373_11_gram0_run32_eq : (box1373_11_gram0_run24.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a821a8a498a865a265a194918431846084)) = box1373_11_gram0_run32 := by decide +kernel

private def box1373_11_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_run32.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a8))).map Grid.toRows)
private def box1373_11_gram0_run40 : Option (Grid 12) := box1373_11_gram0_run40Rows.map Grid.ofRows
private theorem box1373_11_gram0_run40_eq : (box1373_11_gram0_run32.bind (run row1373Orientation.signs 8 0x40638431803140316480612064a861a8)) = box1373_11_gram0_run40 := by decide +kernel

private theorem box1373_11_gram0_run : box1373_11_start.bind (run row1373Orientation.signs 48 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5a8659384318461839143658284313180) = box1373_11_gram0_run40 :=
  run_from_eq row1373Orientation.signs 8 40 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5a8659384318461839143658284313180 box1373_11_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 32 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5 box1373_11_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 24 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265 box1373_11_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 16 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a9 box1373_11_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 8 0x40638431803140316480612064a861a821a8a498a865a265a194918431846084 box1373_11_gram0_run32_eq (box1373_11_gram0_run40_eq)))))

private def box1373_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_11_gram0_run40 0 0 0 5 (92181545044252) false).map Grid.toRows)
private def box1373_11_gram0_left : Option (Grid 12) := box1373_11_gram0_leftRows.map Grid.ofRows
private theorem box1373_11_gram0_left_eq : splitChild? row1373Orientation.signs box1373_11_gram0_run40 0 0 0 5 (92181545044252) false = box1373_11_gram0_left := by decide +kernel

private def box1373_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_11_gram0_run40 0 0 0 5 (92181545044252) true).map Grid.toRows)
private def box1373_11_gram0_right : Option (Grid 12) := box1373_11_gram0_rightRows.map Grid.ofRows
private theorem box1373_11_gram0_right_eq : splitChild? row1373Orientation.signs box1373_11_gram0_run40 0 0 0 5 (92181545044252) true = box1373_11_gram0_right := by decide +kernel

private def box1373_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_left.bind (run row1373Orientation.signs 8 0x8043a182a481a381612064a882a5538460845470a182a2812150))).map Grid.toRows)
private def box1373_11_gram1_run0 : Option (Grid 12) := box1373_11_gram1_run0Rows.map Grid.ofRows
private theorem box1373_11_gram1_run0_eq : (box1373_11_gram0_left.bind (run row1373Orientation.signs 8 0x8043a182a481a381612064a882a5538460845470a182a2812150)) = box1373_11_gram1_run0 := by decide +kernel

private def box1373_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram1_run0.bind (run row1373Orientation.signs 5 0x8043a182a481a3816120))).map Grid.toRows)
private def box1373_11_gram1_run8 : Option (Grid 12) := box1373_11_gram1_run8Rows.map Grid.ofRows
private theorem box1373_11_gram1_run8_eq : (box1373_11_gram1_run0.bind (run row1373Orientation.signs 5 0x8043a182a481a3816120)) = box1373_11_gram1_run8 := by decide +kernel

private theorem box1373_11_gram1_run : box1373_11_gram0_left.bind (run row1373Orientation.signs 13 0x8043a182a481a381612064a882a5538460845470a182a2812150) = box1373_11_gram1_run8 :=
  run_from_eq row1373Orientation.signs 8 5 0x8043a182a481a381612064a882a5538460845470a182a2812150 box1373_11_gram1_run0_eq (box1373_11_gram1_run8_eq)

private def box1373_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_11_gram1_run8 0 0 3 5 (-109474947156602) false).map Grid.toRows)
private def box1373_11_gram1_left : Option (Grid 12) := box1373_11_gram1_leftRows.map Grid.ofRows
private theorem box1373_11_gram1_left_eq : splitChild? row1373Orientation.signs box1373_11_gram1_run8 0 0 3 5 (-109474947156602) false = box1373_11_gram1_left := by decide +kernel

private def box1373_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_11_gram1_run8 0 0 3 5 (-109474947156602) true).map Grid.toRows)
private def box1373_11_gram1_right : Option (Grid 12) := box1373_11_gram1_rightRows.map Grid.ofRows
private theorem box1373_11_gram1_right_eq : splitChild? row1373Orientation.signs box1373_11_gram1_run8 0 0 3 5 (-109474947156602) true = box1373_11_gram1_right := by decide +kernel

private def box1373_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram1_left.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a486548661a5a365a16560844063614364515431))).map Grid.toRows)
private def box1373_11_gram2_run0 : Option (Grid 12) := box1373_11_gram2_run0Rows.map Grid.ofRows
private theorem box1373_11_gram2_run0_eq : (box1373_11_gram1_left.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a486548661a5a365a16560844063614364515431)) = box1373_11_gram2_run0 := by decide +kernel

private def box1373_11_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run0.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a4865486))).map Grid.toRows)
private def box1373_11_gram2_run8 : Option (Grid 12) := box1373_11_gram2_run8Rows.map Grid.ofRows
private theorem box1373_11_gram2_run8_eq : (box1373_11_gram2_run0.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a4865486)) = box1373_11_gram2_run8 := by decide +kernel

private def box1373_11_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run8.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381))).map Grid.toRows)
private def box1373_11_gram2_run16 : Option (Grid 12) := box1373_11_gram2_run16Rows.map Grid.ofRows
private theorem box1373_11_gram2_run16_eq : (box1373_11_gram2_run8.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381)) = box1373_11_gram2_run16 := by decide +kernel

private def box1373_11_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run16.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a8))).map Grid.toRows)
private def box1373_11_gram2_run24 : Option (Grid 12) := box1373_11_gram2_run24Rows.map Grid.ofRows
private theorem box1373_11_gram2_run24_eq : (box1373_11_gram2_run16.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a8)) = box1373_11_gram2_run24 := by decide +kernel

private def box1373_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run24.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a1653264))).map Grid.toRows)
private def box1373_11_gram2_run32 : Option (Grid 12) := box1373_11_gram2_run32Rows.map Grid.ofRows
private theorem box1373_11_gram2_run32_eq : (box1373_11_gram2_run24.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a1653264)) = box1373_11_gram2_run32 := by decide +kernel

private def box1373_11_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run32.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361))).map Grid.toRows)
private def box1373_11_gram2_run40 : Option (Grid 12) := box1373_11_gram2_run40Rows.map Grid.ofRows
private theorem box1373_11_gram2_run40_eq : (box1373_11_gram2_run32.bind (run row1373Orientation.signs 8 0xa65165416120a165a174715454a37163a453a54360325461a361)) = box1373_11_gram2_run40 := by decide +kernel

private def box1373_11_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram2_run40.bind (run row1373Orientation.signs 5 0xa65165416120a165a174))).map Grid.toRows)
private def box1373_11_gram2_run48 : Option (Grid 12) := box1373_11_gram2_run48Rows.map Grid.ofRows
private theorem box1373_11_gram2_run48_eq : (box1373_11_gram2_run40.bind (run row1373Orientation.signs 5 0xa65165416120a165a174)) = box1373_11_gram2_run48 := by decide +kernel

private theorem box1373_11_gram2_run : box1373_11_gram1_left.bind (run row1373Orientation.signs 53 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a486548661a5a365a16560844063614364515431) = box1373_11_gram2_run48 :=
  run_from_eq row1373Orientation.signs 8 45 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a486548661a5a365a16560844063614364515431 box1373_11_gram2_run0_eq (run_from_eq row1373Orientation.signs 8 37 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a4865486 box1373_11_gram2_run8_eq (run_from_eq row1373Orientation.signs 8 29 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381 box1373_11_gram2_run16_eq (run_from_eq row1373Orientation.signs 8 21 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a8 box1373_11_gram2_run24_eq (run_from_eq row1373Orientation.signs 8 13 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a1653264 box1373_11_gram2_run32_eq (run_from_eq row1373Orientation.signs 8 5 0xa65165416120a165a174715454a37163a453a54360325461a361 box1373_11_gram2_run40_eq (box1373_11_gram2_run48_eq))))))

def box1373_11_gram2 : Tree 12 := .close 53 0xa65165416120a165a174715454a37163a453a54360325461a361612064a843a753a632a6a486a165326476a36042a36142516431612064a842a843a7a48682a5a284608440638043a381546164514251612064a843a7a486548661a5a365a16560844063614364515431
private theorem box1373_11_gram2_checked : box1373_11_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box1373_11_gram2_run (by decide +kernel)

private def box1373_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram1_right.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7a487a38553847184a354548354738753))).map Grid.toRows)
private def box1373_11_gram3_run0 : Option (Grid 12) := box1373_11_gram3_run0Rows.map Grid.ofRows
private theorem box1373_11_gram3_run0_eq : (box1373_11_gram1_right.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7a487a38553847184a354548354738753)) = box1373_11_gram3_run0 := by decide +kernel

private def box1373_11_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram3_run0.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7))).map Grid.toRows)
private def box1373_11_gram3_run8 : Option (Grid 12) := box1373_11_gram3_run8Rows.map Grid.ofRows
private theorem box1373_11_gram3_run8_eq : (box1373_11_gram3_run0.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7)) = box1373_11_gram3_run8 := by decide +kernel

private def box1373_11_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram3_run8.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163))).map Grid.toRows)
private def box1373_11_gram3_run16 : Option (Grid 12) := box1373_11_gram3_run16Rows.map Grid.ofRows
private theorem box1373_11_gram3_run16_eq : (box1373_11_gram3_run8.bind (run row1373Orientation.signs 8 0xa651a531612031a661a5a1656084a174a35454a3548386737163)) = box1373_11_gram3_run16 := by decide +kernel

private def box1373_11_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram3_run16.bind (run row1373Orientation.signs 5 0xa651a531612031a661a5))).map Grid.toRows)
private def box1373_11_gram3_run24 : Option (Grid 12) := box1373_11_gram3_run24Rows.map Grid.ofRows
private theorem box1373_11_gram3_run24_eq : (box1373_11_gram3_run16.bind (run row1373Orientation.signs 5 0xa651a531612031a661a5)) = box1373_11_gram3_run24 := by decide +kernel

private theorem box1373_11_gram3_run : box1373_11_gram1_right.bind (run row1373Orientation.signs 29 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7a487a38553847184a354548354738753) = box1373_11_gram3_run24 :=
  run_from_eq row1373Orientation.signs 8 21 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7a487a38553847184a354548354738753 box1373_11_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 13 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7 box1373_11_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 5 0xa651a531612031a661a5a1656084a174a35454a3548386737163 box1373_11_gram3_run16_eq (box1373_11_gram3_run24_eq)))

def box1373_11_gram3 : Tree 12 := .close 29 0xa651a531612031a661a5a1656084a174a35454a3548386737163406387436143a361645176a864a843a7a487a38553847184a354548354738753
private theorem box1373_11_gram3_checked : box1373_11_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box1373_11_gram3_run (by decide +kernel)

def box1373_11_gram1 : Tree 12 := .split 13 0x8043a182a481a381612064a882a5538460845470a182a2812150 3 5 (-109474947156602) box1373_11_gram2 box1373_11_gram3
private theorem box1373_11_gram1_checked : box1373_11_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_11_gram1_run box1373_11_gram1_left_eq box1373_11_gram1_right_eq box1373_11_gram2_checked box1373_11_gram3_checked

private def box1373_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_11_gram0_right.bind (run row1373Orientation.signs 7 0x4085806460436451405154705410))).map Grid.toRows)
private def box1373_11_gram4_run0 : Option (Grid 12) := box1373_11_gram4_run0Rows.map Grid.ofRows
private theorem box1373_11_gram4_run0_eq : (box1373_11_gram0_right.bind (run row1373Orientation.signs 7 0x4085806460436451405154705410)) = box1373_11_gram4_run0 := by decide +kernel

private theorem box1373_11_gram4_run : box1373_11_gram0_right.bind (run row1373Orientation.signs 7 0x4085806460436451405154705410) = box1373_11_gram4_run0 :=
  box1373_11_gram4_run0_eq

def box1373_11_gram4 : Tree 12 := .close 7 0x4085806460436451405154705410
private theorem box1373_11_gram4_checked : box1373_11_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_11_gram4_run (by decide +kernel)

def box1373_11_gram0 : Tree 12 := .split 48 0x40638431803140316480612064a861a821a8a498a865a265a19491843184608491438043a182938140818031403164a996a865a8a49896a5a195a865a2658265649391439381843165a89586328696a5a8659384318461839143658284313180 0 5 (92181545044252) box1373_11_gram1 box1373_11_gram4
private theorem box1373_11_gram0_checked : box1373_11_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_11_start = true :=
  Tree.checkToFrom_split_eq box1373_11_gram0_run box1373_11_gram0_left_eq box1373_11_gram0_right_eq box1373_11_gram1_checked box1373_11_gram4_checked

def box1373_11 : CoherenceTree 12 := .box box1373_11_gram0

theorem box1373_11_checked : box1373_11.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box1373_11_gram0)
    box1373_11_start_eq box1373_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

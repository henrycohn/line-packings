module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27519_3_start : Option (Grid 12) := box27519_3_startRows.map Grid.ofRows
private theorem box27519_3_start_eq : (some (angleStart row27519Pattern row27519Cuts (204896190859312, 205265626766245))) = box27519_3_start := by decide +kernel

private def box27519_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_start.bind (run row27519Orientation.signs 11 0x7184917484a1a184718484a1a184b85384a1a18585a4))).map Grid.toRows)
private def box27519_3_gram0_run0 : Option (Grid 12) := box27519_3_gram0_run0Rows.map Grid.ofRows
private theorem box27519_3_gram0_run0_eq : (box27519_3_start.bind (run row27519Orientation.signs 11 0x7184917484a1a184718484a1a184b85384a1a18585a4)) = box27519_3_gram0_run0 := by decide +kernel

private theorem box27519_3_gram0_run : box27519_3_start.bind (run row27519Orientation.signs 11 0x7184917484a1a184718484a1a184b85384a1a18585a4) = box27519_3_gram0_run0 :=
  box27519_3_gram0_run0_eq

private def box27519_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram0_run0 0 0 5 9 (-100251869947565) false).map Grid.toRows)
private def box27519_3_gram0_left : Option (Grid 12) := box27519_3_gram0_leftRows.map Grid.ofRows
private theorem box27519_3_gram0_left_eq : splitChild? row27519Orientation.signs box27519_3_gram0_run0 0 0 5 9 (-100251869947565) false = box27519_3_gram0_left := by decide +kernel

private def box27519_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram0_run0 0 0 5 9 (-100251869947565) true).map Grid.toRows)
private def box27519_3_gram0_right : Option (Grid 12) := box27519_3_gram0_rightRows.map Grid.ofRows
private theorem box27519_3_gram0_right_eq : splitChild? row27519Orientation.signs box27519_3_gram0_run0 0 0 5 9 (-100251869947565) true = box27519_3_gram0_right := by decide +kernel

private def box27519_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram0_left.bind (run row27519Orientation.signs 19 0x6021216060212160602121606021216060212160706260212160609476919671439571949153))).map Grid.toRows)
private def box27519_3_gram1_run0 : Option (Grid 12) := box27519_3_gram1_run0Rows.map Grid.ofRows
private theorem box27519_3_gram1_run0_eq : (box27519_3_gram0_left.bind (run row27519Orientation.signs 19 0x6021216060212160602121606021216060212160706260212160609476919671439571949153)) = box27519_3_gram1_run0 := by decide +kernel

private theorem box27519_3_gram1_run : box27519_3_gram0_left.bind (run row27519Orientation.signs 19 0x6021216060212160602121606021216060212160706260212160609476919671439571949153) = box27519_3_gram1_run0 :=
  box27519_3_gram1_run0_eq

private def box27519_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram1_run0 0 0 1 9 (101452869375306) false).map Grid.toRows)
private def box27519_3_gram1_left : Option (Grid 12) := box27519_3_gram1_leftRows.map Grid.ofRows
private theorem box27519_3_gram1_left_eq : splitChild? row27519Orientation.signs box27519_3_gram1_run0 0 0 1 9 (101452869375306) false = box27519_3_gram1_left := by decide +kernel

private def box27519_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram1_run0 0 0 1 9 (101452869375306) true).map Grid.toRows)
private def box27519_3_gram1_right : Option (Grid 12) := box27519_3_gram1_rightRows.map Grid.ofRows
private theorem box27519_3_gram1_right_eq : splitChild? row27519Orientation.signs box27519_3_gram1_run0 0 0 1 9 (101452869375306) true = box27519_3_gram1_right := by decide +kernel

private def box27519_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram1_left.bind (run row27519Orientation.signs 25 0x6094906490736072706276917091976173414031719096707620609471848493607270627691439170919671983190317190))).map Grid.toRows)
private def box27519_3_gram2_run0 : Option (Grid 12) := box27519_3_gram2_run0Rows.map Grid.ofRows
private theorem box27519_3_gram2_run0_eq : (box27519_3_gram1_left.bind (run row27519Orientation.signs 25 0x6094906490736072706276917091976173414031719096707620609471848493607270627691439170919671983190317190)) = box27519_3_gram2_run0 := by decide +kernel

private theorem box27519_3_gram2_run : box27519_3_gram1_left.bind (run row27519Orientation.signs 25 0x6094906490736072706276917091976173414031719096707620609471848493607270627691439170919671983190317190) = box27519_3_gram2_run0 :=
  box27519_3_gram2_run0_eq

def box27519_3_gram2 : Tree 12 := .close 25 0x6094906490736072706276917091976173414031719096707620609471848493607270627691439170919671983190317190
private theorem box27519_3_gram2_checked : box27519_3_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_3_gram2_run (by decide +kernel)

private def box27519_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram1_right.bind (run row27519Orientation.signs 22 0x6094706276919671602171902160a7847184a674706284a17691ba95a1956094403195104391509196719031))).map Grid.toRows)
private def box27519_3_gram3_run0 : Option (Grid 12) := box27519_3_gram3_run0Rows.map Grid.ofRows
private theorem box27519_3_gram3_run0_eq : (box27519_3_gram1_right.bind (run row27519Orientation.signs 22 0x6094706276919671602171902160a7847184a674706284a17691ba95a1956094403195104391509196719031)) = box27519_3_gram3_run0 := by decide +kernel

private theorem box27519_3_gram3_run : box27519_3_gram1_right.bind (run row27519Orientation.signs 22 0x6094706276919671602171902160a7847184a674706284a17691ba95a1956094403195104391509196719031) = box27519_3_gram3_run0 :=
  box27519_3_gram3_run0_eq

private def box27519_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram3_run0 0 0 1 9 (124817309152159) false).map Grid.toRows)
private def box27519_3_gram3_left : Option (Grid 12) := box27519_3_gram3_leftRows.map Grid.ofRows
private theorem box27519_3_gram3_left_eq : splitChild? row27519Orientation.signs box27519_3_gram3_run0 0 0 1 9 (124817309152159) false = box27519_3_gram3_left := by decide +kernel

private def box27519_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram3_run0 0 0 1 9 (124817309152159) true).map Grid.toRows)
private def box27519_3_gram3_right : Option (Grid 12) := box27519_3_gram3_rightRows.map Grid.ofRows
private theorem box27519_3_gram3_right_eq : splitChild? row27519Orientation.signs box27519_3_gram3_run0 0 0 1 9 (124817309152159) true = box27519_3_gram3_right := by decide +kernel

private def box27519_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram3_left.bind (run row27519Orientation.signs 32 0x612061b8b8a5ba95b19560948174856465b38672637286a186917691a67196718271a76186418541734154314031719097407620612095103210a6b963946094607270627691549143917091509140919671903171902160))).map Grid.toRows)
private def box27519_3_gram4_run0 : Option (Grid 12) := box27519_3_gram4_run0Rows.map Grid.ofRows
private theorem box27519_3_gram4_run0_eq : (box27519_3_gram3_left.bind (run row27519Orientation.signs 32 0x612061b8b8a5ba95b19560948174856465b38672637286a186917691a67196718271a76186418541734154314031719097407620612095103210a6b963946094607270627691549143917091509140919671903171902160)) = box27519_3_gram4_run0 := by decide +kernel

private def box27519_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram4_run0.bind (run row27519Orientation.signs 12 0x612061b8b8a5ba95b19560948174856465b38672637286a1))).map Grid.toRows)
private def box27519_3_gram4_run32 : Option (Grid 12) := box27519_3_gram4_run32Rows.map Grid.ofRows
private theorem box27519_3_gram4_run32_eq : (box27519_3_gram4_run0.bind (run row27519Orientation.signs 12 0x612061b8b8a5ba95b19560948174856465b38672637286a1)) = box27519_3_gram4_run32 := by decide +kernel

private theorem box27519_3_gram4_run : box27519_3_gram3_left.bind (run row27519Orientation.signs 44 0x612061b8b8a5ba95b19560948174856465b38672637286a186917691a67196718271a76186418541734154314031719097407620612095103210a6b963946094607270627691549143917091509140919671903171902160) = box27519_3_gram4_run32 :=
  run_from_eq row27519Orientation.signs 32 12 0x612061b8b8a5ba95b19560948174856465b38672637286a186917691a67196718271a76186418541734154314031719097407620612095103210a6b963946094607270627691549143917091509140919671903171902160 box27519_3_gram4_run0_eq (box27519_3_gram4_run32_eq)

def box27519_3_gram4 : Tree 12 := .close 44 0x612061b8b8a5ba95b19560948174856465b38672637286a186917691a67196718271a76186418541734154314031719097407620612095103210a6b963946094607270627691549143917091509140919671903171902160
private theorem box27519_3_gram4_checked : box27519_3_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_3_gram4_run (by decide +kernel)

private def box27519_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram3_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_3_gram5_run0 : Option (Grid 12) := box27519_3_gram5_run0Rows.map Grid.ofRows
private theorem box27519_3_gram5_run0_eq : (box27519_3_gram3_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_3_gram5_run0 := by decide +kernel

private theorem box27519_3_gram5_run : box27519_3_gram3_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_3_gram5_run0 :=
  box27519_3_gram5_run0_eq

def box27519_3_gram5 : Tree 12 := .close 1 0x9051
private theorem box27519_3_gram5_checked : box27519_3_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27519_3_gram5_run (by decide +kernel)

def box27519_3_gram3 : Tree 12 := .split 22 0x6094706276919671602171902160a7847184a674706284a17691ba95a1956094403195104391509196719031 1 9 (124817309152159) box27519_3_gram4 box27519_3_gram5
private theorem box27519_3_gram3_checked : box27519_3_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_3_gram3_run box27519_3_gram3_left_eq box27519_3_gram3_right_eq box27519_3_gram4_checked box27519_3_gram5_checked

def box27519_3_gram1 : Tree 12 := .split 19 0x6021216060212160602121606021216060212160706260212160609476919671439571949153 1 9 (101452869375306) box27519_3_gram2 box27519_3_gram3
private theorem box27519_3_gram1_checked : box27519_3_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_3_gram1_run box27519_3_gram1_left_eq box27519_3_gram1_right_eq box27519_3_gram2_checked box27519_3_gram3_checked

private def box27519_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram0_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_3_gram6_run0 : Option (Grid 12) := box27519_3_gram6_run0Rows.map Grid.ofRows
private theorem box27519_3_gram6_run0_eq : (box27519_3_gram0_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_3_gram6_run0 := by decide +kernel

private theorem box27519_3_gram6_run : box27519_3_gram0_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_3_gram6_run0 :=
  box27519_3_gram6_run0_eq

private def box27519_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram6_run0 0 0 1 9 (129994808293923) false).map Grid.toRows)
private def box27519_3_gram6_left : Option (Grid 12) := box27519_3_gram6_leftRows.map Grid.ofRows
private theorem box27519_3_gram6_left_eq : splitChild? row27519Orientation.signs box27519_3_gram6_run0 0 0 1 9 (129994808293923) false = box27519_3_gram6_left := by decide +kernel

private def box27519_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram6_run0 0 0 1 9 (129994808293923) true).map Grid.toRows)
private def box27519_3_gram6_right : Option (Grid 12) := box27519_3_gram6_rightRows.map Grid.ofRows
private theorem box27519_3_gram6_right_eq : splitChild? row27519Orientation.signs box27519_3_gram6_run0 0 0 1 9 (129994808293923) true = box27519_3_gram6_right := by decide +kernel

private def box27519_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram6_left.bind (run row27519Orientation.signs 4 0x7062769160949671))).map Grid.toRows)
private def box27519_3_gram7_run0 : Option (Grid 12) := box27519_3_gram7_run0Rows.map Grid.ofRows
private theorem box27519_3_gram7_run0_eq : (box27519_3_gram6_left.bind (run row27519Orientation.signs 4 0x7062769160949671)) = box27519_3_gram7_run0 := by decide +kernel

private theorem box27519_3_gram7_run : box27519_3_gram6_left.bind (run row27519Orientation.signs 4 0x7062769160949671) = box27519_3_gram7_run0 :=
  box27519_3_gram7_run0_eq

private def box27519_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram7_run0 0 0 5 9 (-58540067552104) false).map Grid.toRows)
private def box27519_3_gram7_left : Option (Grid 12) := box27519_3_gram7_leftRows.map Grid.ofRows
private theorem box27519_3_gram7_left_eq : splitChild? row27519Orientation.signs box27519_3_gram7_run0 0 0 5 9 (-58540067552104) false = box27519_3_gram7_left := by decide +kernel

private def box27519_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram7_run0 0 0 5 9 (-58540067552104) true).map Grid.toRows)
private def box27519_3_gram7_right : Option (Grid 12) := box27519_3_gram7_rightRows.map Grid.ofRows
private theorem box27519_3_gram7_right_eq : splitChild? row27519Orientation.signs box27519_3_gram7_run0 0 0 5 9 (-58540067552104) true = box27519_3_gram7_right := by decide +kernel

private def box27519_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram7_left.bind (run row27519Orientation.signs 32 0x732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270213060947062769196717190ba9560947062769196717190))).map Grid.toRows)
private def box27519_3_gram8_run0 : Option (Grid 12) := box27519_3_gram8_run0Rows.map Grid.ofRows
private theorem box27519_3_gram8_run0_eq : (box27519_3_gram7_left.bind (run row27519Orientation.signs 32 0x732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270213060947062769196717190ba9560947062769196717190)) = box27519_3_gram8_run0 := by decide +kernel

private def box27519_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram8_run0.bind (run row27519Orientation.signs 7 0x7320321021303210327021303210))).map Grid.toRows)
private def box27519_3_gram8_run32 : Option (Grid 12) := box27519_3_gram8_run32Rows.map Grid.ofRows
private theorem box27519_3_gram8_run32_eq : (box27519_3_gram8_run0.bind (run row27519Orientation.signs 7 0x7320321021303210327021303210)) = box27519_3_gram8_run32 := by decide +kernel

private theorem box27519_3_gram8_run : box27519_3_gram7_left.bind (run row27519Orientation.signs 39 0x732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270213060947062769196717190ba9560947062769196717190) = box27519_3_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 7 0x732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270213060947062769196717190ba9560947062769196717190 box27519_3_gram8_run0_eq (box27519_3_gram8_run32_eq)

private def box27519_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram8_run32 0 0 1 9 (92359399057762) false).map Grid.toRows)
private def box27519_3_gram8_left : Option (Grid 12) := box27519_3_gram8_leftRows.map Grid.ofRows
private theorem box27519_3_gram8_left_eq : splitChild? row27519Orientation.signs box27519_3_gram8_run32 0 0 1 9 (92359399057762) false = box27519_3_gram8_left := by decide +kernel

private def box27519_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram8_run32 0 0 1 9 (92359399057762) true).map Grid.toRows)
private def box27519_3_gram8_right : Option (Grid 12) := box27519_3_gram8_rightRows.map Grid.ofRows
private theorem box27519_3_gram8_right_eq : splitChild? row27519Orientation.signs box27519_3_gram8_run32 0 0 1 9 (92359399057762) true = box27519_3_gram8_right := by decide +kernel

private def box27519_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram8_left.bind (run row27519Orientation.signs 7 0x9064607276917091409196719031))).map Grid.toRows)
private def box27519_3_gram9_run0 : Option (Grid 12) := box27519_3_gram9_run0Rows.map Grid.ofRows
private theorem box27519_3_gram9_run0_eq : (box27519_3_gram8_left.bind (run row27519Orientation.signs 7 0x9064607276917091409196719031)) = box27519_3_gram9_run0 := by decide +kernel

private theorem box27519_3_gram9_run : box27519_3_gram8_left.bind (run row27519Orientation.signs 7 0x9064607276917091409196719031) = box27519_3_gram9_run0 :=
  box27519_3_gram9_run0_eq

def box27519_3_gram9 : Tree 12 := .close 7 0x9064607276917091409196719031
private theorem box27519_3_gram9_checked : box27519_3_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27519_3_gram9_run (by decide +kernel)

private def box27519_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram8_right.bind (run row27519Orientation.signs 32 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b2618261526132618641963186217190974021306120a6b9b1656394609465b38672637270627691827132617341963140316021719032706120639460946372706276914391967190317190))).map Grid.toRows)
private def box27519_3_gram10_run0 : Option (Grid 12) := box27519_3_gram10_run0Rows.map Grid.ofRows
private theorem box27519_3_gram10_run0_eq : (box27519_3_gram8_right.bind (run row27519Orientation.signs 32 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b2618261526132618641963186217190974021306120a6b9b1656394609465b38672637270627691827132617341963140316021719032706120639460946372706276914391967190317190)) = box27519_3_gram10_run0 := by decide +kernel

private def box27519_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram10_run0.bind (run row27519Orientation.signs 25 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b26182615261326186419631))).map Grid.toRows)
private def box27519_3_gram10_run32 : Option (Grid 12) := box27519_3_gram10_run32Rows.map Grid.ofRows
private theorem box27519_3_gram10_run32_eq : (box27519_3_gram10_run0.bind (run row27519Orientation.signs 25 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b26182615261326186419631)) = box27519_3_gram10_run32 := by decide +kernel

private theorem box27519_3_gram10_run : box27519_3_gram8_right.bind (run row27519Orientation.signs 57 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b2618261526132618641963186217190974021306120a6b9b1656394609465b38672637270627691827132617341963140316021719032706120639460946372706276914391967190317190) = box27519_3_gram10_run32 :=
  run_from_eq row27519Orientation.signs 32 25 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b2618261526132618641963186217190974021306120a6b9b1656394609465b38672637270627691827132617341963140316021719032706120639460946372706276914391967190317190 box27519_3_gram10_run0_eq (box27519_3_gram10_run32_eq)

def box27519_3_gram10 : Tree 12 := .close 57 0xa651a62121303210a6b9a287a186a2b5a1b5a784817465b38493b16363727691a78198615361b2618261526132618641963186217190974021306120a6b9b1656394609465b38672637270627691827132617341963140316021719032706120639460946372706276914391967190317190
private theorem box27519_3_gram10_checked : box27519_3_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27519_3_gram10_run (by decide +kernel)

def box27519_3_gram8 : Tree 12 := .split 39 0x732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270213060947062769196717190ba9560947062769196717190 1 9 (92359399057762) box27519_3_gram9 box27519_3_gram10
private theorem box27519_3_gram8_checked : box27519_3_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27519_3_gram8_run box27519_3_gram8_left_eq box27519_3_gram8_right_eq box27519_3_gram9_checked box27519_3_gram10_checked

private def box27519_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_3_gram11_run0 : Option (Grid 12) := box27519_3_gram11_run0Rows.map Grid.ofRows
private theorem box27519_3_gram11_run0_eq : (box27519_3_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_3_gram11_run0 := by decide +kernel

private theorem box27519_3_gram11_run : box27519_3_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_3_gram11_run0 :=
  box27519_3_gram11_run0_eq

def box27519_3_gram11 : Tree 12 := .close 2 0x95baba95
private theorem box27519_3_gram11_checked : box27519_3_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27519_3_gram11_run (by decide +kernel)

def box27519_3_gram7 : Tree 12 := .split 4 0x7062769160949671 5 9 (-58540067552104) box27519_3_gram8 box27519_3_gram11
private theorem box27519_3_gram7_checked : box27519_3_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27519_3_gram7_run box27519_3_gram7_left_eq box27519_3_gram7_right_eq box27519_3_gram8_checked box27519_3_gram11_checked

private def box27519_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1))).map Grid.toRows)
private def box27519_3_gram12_run0 : Option (Grid 12) := box27519_3_gram12_run0Rows.map Grid.ofRows
private theorem box27519_3_gram12_run0_eq : (box27519_3_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1)) = box27519_3_gram12_run0 := by decide +kernel

private theorem box27519_3_gram12_run : box27519_3_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1) = box27519_3_gram12_run0 :=
  box27519_3_gram12_run0_eq

private def box27519_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram12_run0 0 0 5 9 (-58540067552104) false).map Grid.toRows)
private def box27519_3_gram12_left : Option (Grid 12) := box27519_3_gram12_leftRows.map Grid.ofRows
private theorem box27519_3_gram12_left_eq : splitChild? row27519Orientation.signs box27519_3_gram12_run0 0 0 5 9 (-58540067552104) false = box27519_3_gram12_left := by decide +kernel

private def box27519_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram12_run0 0 0 5 9 (-58540067552104) true).map Grid.toRows)
private def box27519_3_gram12_right : Option (Grid 12) := box27519_3_gram12_rightRows.map Grid.ofRows
private theorem box27519_3_gram12_right_eq : splitChild? row27519Orientation.signs box27519_3_gram12_run0 0 0 5 9 (-58540067552104) true = box27519_3_gram12_right := by decide +kernel

private def box27519_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram12_left.bind (run row27519Orientation.signs 8 0xa784718484a1a193b8a9a3b5ba95b195))).map Grid.toRows)
private def box27519_3_gram13_run0 : Option (Grid 12) := box27519_3_gram13_run0Rows.map Grid.ofRows
private theorem box27519_3_gram13_run0_eq : (box27519_3_gram12_left.bind (run row27519Orientation.signs 8 0xa784718484a1a193b8a9a3b5ba95b195)) = box27519_3_gram13_run0 := by decide +kernel

private theorem box27519_3_gram13_run : box27519_3_gram12_left.bind (run row27519Orientation.signs 8 0xa784718484a1a193b8a9a3b5ba95b195) = box27519_3_gram13_run0 :=
  box27519_3_gram13_run0_eq

private def box27519_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram13_run0 0 0 1 9 (156115317946493) false).map Grid.toRows)
private def box27519_3_gram13_left : Option (Grid 12) := box27519_3_gram13_leftRows.map Grid.ofRows
private theorem box27519_3_gram13_left_eq : splitChild? row27519Orientation.signs box27519_3_gram13_run0 0 0 1 9 (156115317946493) false = box27519_3_gram13_left := by decide +kernel

private def box27519_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_3_gram13_run0 0 0 1 9 (156115317946493) true).map Grid.toRows)
private def box27519_3_gram13_right : Option (Grid 12) := box27519_3_gram13_rightRows.map Grid.ofRows
private theorem box27519_3_gram13_right_eq : splitChild? row27519Orientation.signs box27519_3_gram13_run0 0 0 1 9 (156115317946493) true = box27519_3_gram13_right := by decide +kernel

private def box27519_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram13_left.bind (run row27519Orientation.signs 32 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193637276a1a7817390719032703210b3a9a3b57062a6b17691719021606120b3a960947062a3414031602121605210639461946094819376914391509140919031))).map Grid.toRows)
private def box27519_3_gram14_run0 : Option (Grid 12) := box27519_3_gram14_run0Rows.map Grid.ofRows
private theorem box27519_3_gram14_run0_eq : (box27519_3_gram13_left.bind (run row27519Orientation.signs 32 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193637276a1a7817390719032703210b3a9a3b57062a6b17691719021606120b3a960947062a3414031602121605210639461946094819376914391509140919031)) = box27519_3_gram14_run0 := by decide +kernel

private def box27519_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram14_run0.bind (run row27519Orientation.signs 23 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193))).map Grid.toRows)
private def box27519_3_gram14_run32 : Option (Grid 12) := box27519_3_gram14_run32Rows.map Grid.ofRows
private theorem box27519_3_gram14_run32_eq : (box27519_3_gram14_run0.bind (run row27519Orientation.signs 23 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193)) = box27519_3_gram14_run32 := by decide +kernel

private theorem box27519_3_gram14_run : box27519_3_gram13_left.bind (run row27519Orientation.signs 55 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193637276a1a7817390719032703210b3a9a3b57062a6b17691719021606120b3a960947062a3414031602121605210639461946094819376914391509140919031) = box27519_3_gram14_run32 :=
  run_from_eq row27519Orientation.signs 32 23 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193637276a1a7817390719032703210b3a9a3b57062a6b17691719021606120b3a960947062a3414031602121605210639461946094819376914391509140919031 box27519_3_gram14_run0_eq (box27519_3_gram14_run32_eq)

def box27519_3_gram14 : Tree 12 := .close 55 0xa186a165a6b1a681a671864186212130612032656394609465b38672635282b1b8a1b26152619631213065b3a193637276a1a7817390719032703210b3a9a3b57062a6b17691719021606120b3a960947062a3414031602121605210639461946094819376914391509140919031
private theorem box27519_3_gram14_checked : box27519_3_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27519_3_gram14_run (by decide +kernel)

private def box27519_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram13_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_3_gram15_run0 : Option (Grid 12) := box27519_3_gram15_run0Rows.map Grid.ofRows
private theorem box27519_3_gram15_run0_eq : (box27519_3_gram13_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_3_gram15_run0 := by decide +kernel

private theorem box27519_3_gram15_run : box27519_3_gram13_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_3_gram15_run0 :=
  box27519_3_gram15_run0_eq

def box27519_3_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_3_gram15_checked : box27519_3_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27519_3_gram15_run (by decide +kernel)

def box27519_3_gram13 : Tree 12 := .split 8 0xa784718484a1a193b8a9a3b5ba95b195 1 9 (156115317946493) box27519_3_gram14 box27519_3_gram15
private theorem box27519_3_gram13_checked : box27519_3_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27519_3_gram13_run box27519_3_gram13_left_eq box27519_3_gram13_right_eq box27519_3_gram14_checked box27519_3_gram15_checked

private def box27519_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_3_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_3_gram16_run0 : Option (Grid 12) := box27519_3_gram16_run0Rows.map Grid.ofRows
private theorem box27519_3_gram16_run0_eq : (box27519_3_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_3_gram16_run0 := by decide +kernel

private theorem box27519_3_gram16_run : box27519_3_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_3_gram16_run0 :=
  box27519_3_gram16_run0_eq

def box27519_3_gram16 : Tree 12 := .close 2 0x95baba95
private theorem box27519_3_gram16_checked : box27519_3_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_3_gram16_run (by decide +kernel)

def box27519_3_gram12 : Tree 12 := .split 3 0xa6b996b198a1 5 9 (-58540067552104) box27519_3_gram13 box27519_3_gram16
private theorem box27519_3_gram12_checked : box27519_3_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27519_3_gram12_run box27519_3_gram12_left_eq box27519_3_gram12_right_eq box27519_3_gram13_checked box27519_3_gram16_checked

def box27519_3_gram6 : Tree 12 := .split 1 0xba95 1 9 (129994808293923) box27519_3_gram7 box27519_3_gram12
private theorem box27519_3_gram6_checked : box27519_3_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_3_gram6_run box27519_3_gram6_left_eq box27519_3_gram6_right_eq box27519_3_gram7_checked box27519_3_gram12_checked

def box27519_3_gram0 : Tree 12 := .split 11 0x7184917484a1a184718484a1a184b85384a1a18585a4 5 9 (-100251869947565) box27519_3_gram1 box27519_3_gram6
private theorem box27519_3_gram0_checked : box27519_3_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_3_start = true :=
  Tree.checkToFrom_split_eq box27519_3_gram0_run box27519_3_gram0_left_eq box27519_3_gram0_right_eq box27519_3_gram1_checked box27519_3_gram6_checked

def box27519_3 : CoherenceTree 12 := .box box27519_3_gram0

theorem box27519_3_checked : box27519_3.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27519_3_gram0)
    box27519_3_start_eq box27519_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

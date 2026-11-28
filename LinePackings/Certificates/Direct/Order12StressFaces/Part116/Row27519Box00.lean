module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27519_0_start : Option (Grid 12) := box27519_0_startRows.map Grid.ofRows
private theorem box27519_0_start_eq : (some (angleStart row27519Pattern row27519Cuts (203787883138514, 204157319045446))) = box27519_0_start := by decide +kernel

private def box27519_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_start.bind (run row27519Orientation.signs 6 0x91747184b85384a7b16585a4))).map Grid.toRows)
private def box27519_0_gram0_run0 : Option (Grid 12) := box27519_0_gram0_run0Rows.map Grid.ofRows
private theorem box27519_0_gram0_run0_eq : (box27519_0_start.bind (run row27519Orientation.signs 6 0x91747184b85384a7b16585a4)) = box27519_0_gram0_run0 := by decide +kernel

private theorem box27519_0_gram0_run : box27519_0_start.bind (run row27519Orientation.signs 6 0x91747184b85384a7b16585a4) = box27519_0_gram0_run0 :=
  box27519_0_gram0_run0_eq

private def box27519_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram0_run0 0 0 5 9 (-100607110206996) false).map Grid.toRows)
private def box27519_0_gram0_left : Option (Grid 12) := box27519_0_gram0_leftRows.map Grid.ofRows
private theorem box27519_0_gram0_left_eq : splitChild? row27519Orientation.signs box27519_0_gram0_run0 0 0 5 9 (-100607110206996) false = box27519_0_gram0_left := by decide +kernel

private def box27519_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram0_run0 0 0 5 9 (-100607110206996) true).map Grid.toRows)
private def box27519_0_gram0_right : Option (Grid 12) := box27519_0_gram0_rightRows.map Grid.ofRows
private theorem box27519_0_gram0_right_eq : splitChild? row27519Orientation.signs box27519_0_gram0_run0 0 0 5 9 (-100607110206996) true = box27519_0_gram0_right := by decide +kernel

private def box27519_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram0_left.bind (run row27519Orientation.signs 3 0x609496719153))).map Grid.toRows)
private def box27519_0_gram1_run0 : Option (Grid 12) := box27519_0_gram1_run0Rows.map Grid.ofRows
private theorem box27519_0_gram1_run0_eq : (box27519_0_gram0_left.bind (run row27519Orientation.signs 3 0x609496719153)) = box27519_0_gram1_run0 := by decide +kernel

private theorem box27519_0_gram1_run : box27519_0_gram0_left.bind (run row27519Orientation.signs 3 0x609496719153) = box27519_0_gram1_run0 :=
  box27519_0_gram1_run0_eq

private def box27519_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram1_run0 0 0 1 9 (99063635559552) false).map Grid.toRows)
private def box27519_0_gram1_left : Option (Grid 12) := box27519_0_gram1_leftRows.map Grid.ofRows
private theorem box27519_0_gram1_left_eq : splitChild? row27519Orientation.signs box27519_0_gram1_run0 0 0 1 9 (99063635559552) false = box27519_0_gram1_left := by decide +kernel

private def box27519_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram1_run0 0 0 1 9 (99063635559552) true).map Grid.toRows)
private def box27519_0_gram1_right : Option (Grid 12) := box27519_0_gram1_rightRows.map Grid.ofRows
private theorem box27519_0_gram1_right_eq : splitChild? row27519Orientation.signs box27519_0_gram1_run0 0 0 1 9 (99063635559552) true = box27519_0_gram1_right := by decide +kernel

private def box27519_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram1_left.bind (run row27519Orientation.signs 17 0x70646072706276917091976171907620609471848493607270627691439170919671))).map Grid.toRows)
private def box27519_0_gram2_run0 : Option (Grid 12) := box27519_0_gram2_run0Rows.map Grid.ofRows
private theorem box27519_0_gram2_run0_eq : (box27519_0_gram1_left.bind (run row27519Orientation.signs 17 0x70646072706276917091976171907620609471848493607270627691439170919671)) = box27519_0_gram2_run0 := by decide +kernel

private theorem box27519_0_gram2_run : box27519_0_gram1_left.bind (run row27519Orientation.signs 17 0x70646072706276917091976171907620609471848493607270627691439170919671) = box27519_0_gram2_run0 :=
  box27519_0_gram2_run0_eq

def box27519_0_gram2 : Tree 12 := .close 17 0x70646072706276917091976171907620609471848493607270627691439170919671
private theorem box27519_0_gram2_checked : box27519_0_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_0_gram2_run (by decide +kernel)

private def box27519_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram1_right.bind (run row27519Orientation.signs 3 0x98a143919031))).map Grid.toRows)
private def box27519_0_gram3_run0 : Option (Grid 12) := box27519_0_gram3_run0Rows.map Grid.ofRows
private theorem box27519_0_gram3_run0_eq : (box27519_0_gram1_right.bind (run row27519Orientation.signs 3 0x98a143919031)) = box27519_0_gram3_run0 := by decide +kernel

private theorem box27519_0_gram3_run : box27519_0_gram1_right.bind (run row27519Orientation.signs 3 0x98a143919031) = box27519_0_gram3_run0 :=
  box27519_0_gram3_run0_eq

private def box27519_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram3_run0 0 0 5 9 (-125441015463037) false).map Grid.toRows)
private def box27519_0_gram3_left : Option (Grid 12) := box27519_0_gram3_leftRows.map Grid.ofRows
private theorem box27519_0_gram3_left_eq : splitChild? row27519Orientation.signs box27519_0_gram3_run0 0 0 5 9 (-125441015463037) false = box27519_0_gram3_left := by decide +kernel

private def box27519_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram3_run0 0 0 5 9 (-125441015463037) true).map Grid.toRows)
private def box27519_0_gram3_right : Option (Grid 12) := box27519_0_gram3_rightRows.map Grid.ofRows
private theorem box27519_0_gram3_right_eq : splitChild? row27519Orientation.signs box27519_0_gram3_run0 0 0 5 9 (-125441015463037) true = box27519_0_gram3_right := by decide +kernel

private def box27519_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram3_left.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_0_gram4_run0 : Option (Grid 12) := box27519_0_gram4_run0Rows.map Grid.ofRows
private theorem box27519_0_gram4_run0_eq : (box27519_0_gram3_left.bind (run row27519Orientation.signs 1 0x9051)) = box27519_0_gram4_run0 := by decide +kernel

private theorem box27519_0_gram4_run : box27519_0_gram3_left.bind (run row27519Orientation.signs 1 0x9051) = box27519_0_gram4_run0 :=
  box27519_0_gram4_run0_eq

def box27519_0_gram4 : Tree 12 := .close 1 0x9051
private theorem box27519_0_gram4_checked : box27519_0_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_0_gram4_run (by decide +kernel)

private def box27519_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram3_right.bind (run row27519Orientation.signs 32 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671a761602171902160b3a9a3b56094706276a19671b3a9a3956094a674a3b5a7847184a6b1b8a184a1a6b9b8a9b3a9a3b5ba95b195a195))).map Grid.toRows)
private def box27519_0_gram5_run0 : Option (Grid 12) := box27519_0_gram5_run0Rows.map Grid.ofRows
private theorem box27519_0_gram5_run0_eq : (box27519_0_gram3_right.bind (run row27519Orientation.signs 32 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671a761602171902160b3a9a3b56094706276a19671b3a9a3956094a674a3b5a7847184a6b1b8a184a1a6b9b8a9b3a9a3b5ba95b195a195)) = box27519_0_gram5_run0 := by decide +kernel

private def box27519_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram5_run0.bind (run row27519Orientation.signs 32 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9))).map Grid.toRows)
private def box27519_0_gram5_run32 : Option (Grid 12) := box27519_0_gram5_run32Rows.map Grid.ofRows
private theorem box27519_0_gram5_run32_eq : (box27519_0_gram5_run0.bind (run row27519Orientation.signs 32 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9)) = box27519_0_gram5_run32 := by decide +kernel

private def box27519_0_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram5_run32.bind (run row27519Orientation.signs 1 0xb3a9))).map Grid.toRows)
private def box27519_0_gram5_run64 : Option (Grid 12) := box27519_0_gram5_run64Rows.map Grid.ofRows
private theorem box27519_0_gram5_run64_eq : (box27519_0_gram5_run32.bind (run row27519Orientation.signs 1 0xb3a9)) = box27519_0_gram5_run64 := by decide +kernel

private theorem box27519_0_gram5_run : box27519_0_gram3_right.bind (run row27519Orientation.signs 65 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671a761602171902160b3a9a3b56094706276a19671b3a9a3956094a674a3b5a7847184a6b1b8a184a1a6b9b8a9b3a9a3b5ba95b195a195) = box27519_0_gram5_run64 :=
  run_from_eq row27519Orientation.signs 32 33 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671a761602171902160b3a9a3b56094706276a19671b3a9a3956094a674a3b5a7847184a6b1b8a184a1a6b9b8a9b3a9a3b5ba95b195a195 box27519_0_gram5_run0_eq (run_from_eq row27519Orientation.signs 32 1 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9 box27519_0_gram5_run32_eq (box27519_0_gram5_run64_eq))

private def box27519_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram5_run64 0 0 1 9 (123863069428480) false).map Grid.toRows)
private def box27519_0_gram5_left : Option (Grid 12) := box27519_0_gram5_leftRows.map Grid.ofRows
private theorem box27519_0_gram5_left_eq : splitChild? row27519Orientation.signs box27519_0_gram5_run64 0 0 1 9 (123863069428480) false = box27519_0_gram5_left := by decide +kernel

private def box27519_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram5_run64 0 0 1 9 (123863069428480) true).map Grid.toRows)
private def box27519_0_gram5_right : Option (Grid 12) := box27519_0_gram5_rightRows.map Grid.ofRows
private theorem box27519_0_gram5_right_eq : splitChild? row27519Orientation.signs box27519_0_gram5_run64 0 0 1 9 (123863069428480) true = box27519_0_gram5_right := by decide +kernel

private def box27519_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram5_left.bind (run row27519Orientation.signs 32 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b26152618641b82121307620612052103210a6b9a28732b66394609465b3867263726072706282b176914391709150914091b2819671a76198419031719021603210))).map Grid.toRows)
private def box27519_0_gram6_run0 : Option (Grid 12) := box27519_0_gram6_run0Rows.map Grid.ofRows
private theorem box27519_0_gram6_run0_eq : (box27519_0_gram5_left.bind (run row27519Orientation.signs 32 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b26152618641b82121307620612052103210a6b9a28732b66394609465b3867263726072706282b176914391709150914091b2819671a76198419031719021603210)) = box27519_0_gram6_run0 := by decide +kernel

private def box27519_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram6_run0.bind (run row27519Orientation.signs 13 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b261))).map Grid.toRows)
private def box27519_0_gram6_run32 : Option (Grid 12) := box27519_0_gram6_run32Rows.map Grid.ofRows
private theorem box27519_0_gram6_run32_eq : (box27519_0_gram6_run0.bind (run row27519Orientation.signs 13 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b261)) = box27519_0_gram6_run32 := by decide +kernel

private theorem box27519_0_gram6_run : box27519_0_gram5_left.bind (run row27519Orientation.signs 45 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b26152618641b82121307620612052103210a6b9a28732b66394609465b3867263726072706282b176914391709150914091b2819671a76198419031719021603210) = box27519_0_gram6_run32 :=
  run_from_eq row27519Orientation.signs 32 13 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b26152618641b82121307620612052103210a6b9a28732b66394609465b3867263726072706282b176914391709150914091b2819671a76198419031719021603210 box27519_0_gram6_run0_eq (box27519_0_gram6_run32_eq)

def box27519_0_gram6 : Tree 12 := .close 45 0xa1828162a15286b1a2b182b186a18691b281a671a271a761b26152618641b82121307620612052103210a6b9a28732b66394609465b3867263726072706282b176914391709150914091b2819671a76198419031719021603210
private theorem box27519_0_gram6_checked : box27519_0_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27519_0_gram6_run (by decide +kernel)

private def box27519_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram5_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_0_gram7_run0 : Option (Grid 12) := box27519_0_gram7_run0Rows.map Grid.ofRows
private theorem box27519_0_gram7_run0_eq : (box27519_0_gram5_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_0_gram7_run0 := by decide +kernel

private theorem box27519_0_gram7_run : box27519_0_gram5_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_0_gram7_run0 :=
  box27519_0_gram7_run0_eq

def box27519_0_gram7 : Tree 12 := .close 1 0x9051
private theorem box27519_0_gram7_checked : box27519_0_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_0_gram7_run (by decide +kernel)

def box27519_0_gram5 : Tree 12 := .split 65 0xb3a973a8a3b563946094706282b176a1b2819671a761602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671602171902160b3a9a3b56094706276a19671a761602171902160b3a9a3b56094706276a19671b3a9a3956094a674a3b5a7847184a6b1b8a184a1a6b9b8a9b3a9a3b5ba95b195a195 1 9 (123863069428480) box27519_0_gram6 box27519_0_gram7
private theorem box27519_0_gram5_checked : box27519_0_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27519_0_gram5_run box27519_0_gram5_left_eq box27519_0_gram5_right_eq box27519_0_gram6_checked box27519_0_gram7_checked

def box27519_0_gram3 : Tree 12 := .split 3 0x98a143919031 5 9 (-125441015463037) box27519_0_gram4 box27519_0_gram5
private theorem box27519_0_gram3_checked : box27519_0_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_0_gram3_run box27519_0_gram3_left_eq box27519_0_gram3_right_eq box27519_0_gram4_checked box27519_0_gram5_checked

def box27519_0_gram1 : Tree 12 := .split 3 0x609496719153 1 9 (99063635559552) box27519_0_gram2 box27519_0_gram3
private theorem box27519_0_gram1_checked : box27519_0_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_0_gram1_run box27519_0_gram1_left_eq box27519_0_gram1_right_eq box27519_0_gram2_checked box27519_0_gram3_checked

private def box27519_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram0_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_0_gram8_run0 : Option (Grid 12) := box27519_0_gram8_run0Rows.map Grid.ofRows
private theorem box27519_0_gram8_run0_eq : (box27519_0_gram0_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_0_gram8_run0 := by decide +kernel

private theorem box27519_0_gram8_run : box27519_0_gram0_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_0_gram8_run0 :=
  box27519_0_gram8_run0_eq

private def box27519_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram8_run0 0 0 1 9 (126793617738482) false).map Grid.toRows)
private def box27519_0_gram8_left : Option (Grid 12) := box27519_0_gram8_leftRows.map Grid.ofRows
private theorem box27519_0_gram8_left_eq : splitChild? row27519Orientation.signs box27519_0_gram8_run0 0 0 1 9 (126793617738482) false = box27519_0_gram8_left := by decide +kernel

private def box27519_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram8_run0 0 0 1 9 (126793617738482) true).map Grid.toRows)
private def box27519_0_gram8_right : Option (Grid 12) := box27519_0_gram8_rightRows.map Grid.ofRows
private theorem box27519_0_gram8_right_eq : splitChild? row27519Orientation.signs box27519_0_gram8_run0 0 0 1 9 (126793617738482) true = box27519_0_gram8_right := by decide +kernel

private def box27519_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram8_left.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b16363727062769132709740213073203210639460947184917470627691967184717190327097402130321060947184917470627691439196718471602171903270213032106094a18471849174706276919671847171903270213032106094718470627691967184717190327021606094706276919671719460949671))).map Grid.toRows)
private def box27519_0_gram9_run0 : Option (Grid 12) := box27519_0_gram9_run0Rows.map Grid.ofRows
private theorem box27519_0_gram9_run0_eq : (box27519_0_gram8_left.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b16363727062769132709740213073203210639460947184917470627691967184717190327097402130321060947184917470627691439196718471602171903270213032106094a18471849174706276919671847171903270213032106094718470627691967184717190327021606094706276919671719460949671)) = box27519_0_gram9_run0 := by decide +kernel

private def box27519_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram9_run0.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b163637270627691327097402130732032106394609471849174706276919671847171903270974021303210609471849174706276914391967184716021))).map Grid.toRows)
private def box27519_0_gram9_run32 : Option (Grid 12) := box27519_0_gram9_run32Rows.map Grid.ofRows
private theorem box27519_0_gram9_run32_eq : (box27519_0_gram9_run0.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b163637270627691327097402130732032106394609471849174706276919671847171903270974021303210609471849174706276914391967184716021)) = box27519_0_gram9_run32 := by decide +kernel

private def box27519_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram9_run32.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b17691963171903270))).map Grid.toRows)
private def box27519_0_gram9_run64 : Option (Grid 12) := box27519_0_gram9_run64Rows.map Grid.ofRows
private theorem box27519_0_gram9_run64_eq : (box27519_0_gram9_run32.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b17691963171903270)) = box27519_0_gram9_run64 := by decide +kernel

private def box27519_0_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram9_run64.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a25171903270))).map Grid.toRows)
private def box27519_0_gram9_run96 : Option (Grid 12) := box27519_0_gram9_run96Rows.map Grid.ofRows
private theorem box27519_0_gram9_run96_eq : (box27519_0_gram9_run64.bind (run row27519Orientation.signs 32 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a25171903270)) = box27519_0_gram9_run96 := by decide +kernel

private def box27519_0_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram9_run96.bind (run row27519Orientation.signs 15 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1))).map Grid.toRows)
private def box27519_0_gram9_run128 : Option (Grid 12) := box27519_0_gram9_run128Rows.map Grid.ofRows
private theorem box27519_0_gram9_run128_eq : (box27519_0_gram9_run96.bind (run row27519Orientation.signs 15 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1)) = box27519_0_gram9_run128 := by decide +kernel

private theorem box27519_0_gram9_run : box27519_0_gram8_left.bind (run row27519Orientation.signs 143 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b16363727062769132709740213073203210639460947184917470627691967184717190327097402130321060947184917470627691439196718471602171903270213032106094a18471849174706276919671847171903270213032106094718470627691967184717190327021606094706276919671719460949671) = box27519_0_gram9_run128 :=
  run_from_eq row27519Orientation.signs 32 111 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b16363727062769132709740213073203210639460947184917470627691967184717190327097402130321060947184917470627691439196718471602171903270213032106094a18471849174706276919671847171903270213032106094718470627691967184717190327021606094706276919671719460949671 box27519_0_gram9_run0_eq (run_from_eq row27519Orientation.signs 32 79 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b163637270627691327097402130732032106394609471849174706276919671847171903270974021303210609471849174706276914391967184716021 box27519_0_gram9_run32_eq (run_from_eq row27519Orientation.signs 32 47 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b17691963171903270 box27519_0_gram9_run64_eq (run_from_eq row27519Orientation.signs 32 15 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a25171903270 box27519_0_gram9_run96_eq (box27519_0_gram9_run128_eq))))

def box27519_0_gram9 : Tree 12 := .close 143 0xa651a6212130321061a8a287a186a165a7846174a76465b38672637282a1769184715361a261a6218621719032709170974021303210a6b9a287a1b56394a7847184a76465b3b16396538672637270627691439184718271a2517190327091709740213073203210a6b963946094718465b396536372706276914391847152617190327097402130732032106394609465b3706265b176919631719032709174b16363727062769132709740213073203210639460947184917470627691967184717190327097402130321060947184917470627691439196718471602171903270213032106094a18471849174706276919671847171903270213032106094718470627691967184717190327021606094706276919671719460949671
private theorem box27519_0_gram9_checked : box27519_0_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27519_0_gram9_run (by decide +kernel)

private def box27519_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram8_right.bind (run row27519Orientation.signs 2 0x96b198a1))).map Grid.toRows)
private def box27519_0_gram10_run0 : Option (Grid 12) := box27519_0_gram10_run0Rows.map Grid.ofRows
private theorem box27519_0_gram10_run0_eq : (box27519_0_gram8_right.bind (run row27519Orientation.signs 2 0x96b198a1)) = box27519_0_gram10_run0 := by decide +kernel

private theorem box27519_0_gram10_run : box27519_0_gram8_right.bind (run row27519Orientation.signs 2 0x96b198a1) = box27519_0_gram10_run0 :=
  box27519_0_gram10_run0_eq

private def box27519_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram10_run0 0 0 5 9 (-57108494140453) false).map Grid.toRows)
private def box27519_0_gram10_left : Option (Grid 12) := box27519_0_gram10_leftRows.map Grid.ofRows
private theorem box27519_0_gram10_left_eq : splitChild? row27519Orientation.signs box27519_0_gram10_run0 0 0 5 9 (-57108494140453) false = box27519_0_gram10_left := by decide +kernel

private def box27519_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram10_run0 0 0 5 9 (-57108494140453) true).map Grid.toRows)
private def box27519_0_gram10_right : Option (Grid 12) := box27519_0_gram10_rightRows.map Grid.ofRows
private theorem box27519_0_gram10_right_eq : splitChild? row27519Orientation.signs box27519_0_gram10_run0 0 0 5 9 (-57108494140453) true = box27519_0_gram10_right := by decide +kernel

private theorem box27519_0_gram11_run : box27519_0_gram10_left.bind (run row27519Orientation.signs 0 0x0) = box27519_0_gram10_left :=
  run_from_zero row27519Orientation.signs 0 box27519_0_gram10_left

private def box27519_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram10_left 0 0 1 9 (155320330264674) false).map Grid.toRows)
private def box27519_0_gram11_left : Option (Grid 12) := box27519_0_gram11_leftRows.map Grid.ofRows
private theorem box27519_0_gram11_left_eq : splitChild? row27519Orientation.signs box27519_0_gram10_left 0 0 1 9 (155320330264674) false = box27519_0_gram11_left := by decide +kernel

private def box27519_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram10_left 0 0 1 9 (155320330264674) true).map Grid.toRows)
private def box27519_0_gram11_right : Option (Grid 12) := box27519_0_gram11_rightRows.map Grid.ofRows
private theorem box27519_0_gram11_right_eq : splitChild? row27519Orientation.signs box27519_0_gram10_left 0 0 1 9 (155320330264674) true = box27519_0_gram11_right := by decide +kernel

private def box27519_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram11_left.bind (run row27519Orientation.signs 28 0xb3a9a193706276912160a3b5718484a1602171902160b3a9a3b5a1937062b3a9a3b56021216061206094a341403163948193769143919031))).map Grid.toRows)
private def box27519_0_gram12_run0 : Option (Grid 12) := box27519_0_gram12_run0Rows.map Grid.ofRows
private theorem box27519_0_gram12_run0_eq : (box27519_0_gram11_left.bind (run row27519Orientation.signs 28 0xb3a9a193706276912160a3b5718484a1602171902160b3a9a3b5a1937062b3a9a3b56021216061206094a341403163948193769143919031)) = box27519_0_gram12_run0 := by decide +kernel

private theorem box27519_0_gram12_run : box27519_0_gram11_left.bind (run row27519Orientation.signs 28 0xb3a9a193706276912160a3b5718484a1602171902160b3a9a3b5a1937062b3a9a3b56021216061206094a341403163948193769143919031) = box27519_0_gram12_run0 :=
  box27519_0_gram12_run0_eq

private def box27519_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram12_run0 0 0 5 9 (-78857802173725) false).map Grid.toRows)
private def box27519_0_gram12_left : Option (Grid 12) := box27519_0_gram12_leftRows.map Grid.ofRows
private theorem box27519_0_gram12_left_eq : splitChild? row27519Orientation.signs box27519_0_gram12_run0 0 0 5 9 (-78857802173725) false = box27519_0_gram12_left := by decide +kernel

private def box27519_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_0_gram12_run0 0 0 5 9 (-78857802173725) true).map Grid.toRows)
private def box27519_0_gram12_right : Option (Grid 12) := box27519_0_gram12_rightRows.map Grid.ofRows
private theorem box27519_0_gram12_right_eq : splitChild? row27519Orientation.signs box27519_0_gram12_run0 0 0 5 9 (-78857802173725) true = box27519_0_gram12_right := by decide +kernel

private def box27519_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram12_left.bind (run row27519Orientation.signs 24 0x21b3b263637263b132b176a1b261a790a6b9b3a973a8ba95a395b195a195a095a784a05484a154915091a781a0513210))).map Grid.toRows)
private def box27519_0_gram13_run0 : Option (Grid 12) := box27519_0_gram13_run0Rows.map Grid.ofRows
private theorem box27519_0_gram13_run0_eq : (box27519_0_gram12_left.bind (run row27519Orientation.signs 24 0x21b3b263637263b132b176a1b261a790a6b9b3a973a8ba95a395b195a195a095a784a05484a154915091a781a0513210)) = box27519_0_gram13_run0 := by decide +kernel

private theorem box27519_0_gram13_run : box27519_0_gram12_left.bind (run row27519Orientation.signs 24 0x21b3b263637263b132b176a1b261a790a6b9b3a973a8ba95a395b195a195a095a784a05484a154915091a781a0513210) = box27519_0_gram13_run0 :=
  box27519_0_gram13_run0_eq

def box27519_0_gram13 : Tree 12 := .close 24 0x21b3b263637263b132b176a1b261a790a6b9b3a973a8ba95a395b195a195a095a784a05484a154915091a781a0513210
private theorem box27519_0_gram13_checked : box27519_0_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27519_0_gram13_run (by decide +kernel)

private def box27519_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram12_right.bind (run row27519Orientation.signs 32 0xa861864186212130612032106094965386726372a6b163b182b132b176a1b281b261216061206094a78465b3a19396536372a6b163b1b8a184a1a6b9b8a9b3a973a8ba95a395b19565b363727691a78160217390719097403210))).map Grid.toRows)
private def box27519_0_gram14_run0 : Option (Grid 12) := box27519_0_gram14_run0Rows.map Grid.ofRows
private theorem box27519_0_gram14_run0_eq : (box27519_0_gram12_right.bind (run row27519Orientation.signs 32 0xa861864186212130612032106094965386726372a6b163b182b132b176a1b281b261216061206094a78465b3a19396536372a6b163b1b8a184a1a6b9b8a9b3a973a8ba95a395b19565b363727691a78160217390719097403210)) = box27519_0_gram14_run0 := by decide +kernel

private def box27519_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram14_run0.bind (run row27519Orientation.signs 13 0xa861864186212130612032106094965386726372a6b163b182b1))).map Grid.toRows)
private def box27519_0_gram14_run32 : Option (Grid 12) := box27519_0_gram14_run32Rows.map Grid.ofRows
private theorem box27519_0_gram14_run32_eq : (box27519_0_gram14_run0.bind (run row27519Orientation.signs 13 0xa861864186212130612032106094965386726372a6b163b182b1)) = box27519_0_gram14_run32 := by decide +kernel

private theorem box27519_0_gram14_run : box27519_0_gram12_right.bind (run row27519Orientation.signs 45 0xa861864186212130612032106094965386726372a6b163b182b132b176a1b281b261216061206094a78465b3a19396536372a6b163b1b8a184a1a6b9b8a9b3a973a8ba95a395b19565b363727691a78160217390719097403210) = box27519_0_gram14_run32 :=
  run_from_eq row27519Orientation.signs 32 13 0xa861864186212130612032106094965386726372a6b163b182b132b176a1b281b261216061206094a78465b3a19396536372a6b163b1b8a184a1a6b9b8a9b3a973a8ba95a395b19565b363727691a78160217390719097403210 box27519_0_gram14_run0_eq (box27519_0_gram14_run32_eq)

def box27519_0_gram14 : Tree 12 := .close 45 0xa861864186212130612032106094965386726372a6b163b182b132b176a1b281b261216061206094a78465b3a19396536372a6b163b1b8a184a1a6b9b8a9b3a973a8ba95a395b19565b363727691a78160217390719097403210
private theorem box27519_0_gram14_checked : box27519_0_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_0_gram14_run (by decide +kernel)

def box27519_0_gram12 : Tree 12 := .split 28 0xb3a9a193706276912160a3b5718484a1602171902160b3a9a3b5a1937062b3a9a3b56021216061206094a341403163948193769143919031 5 9 (-78857802173725) box27519_0_gram13 box27519_0_gram14
private theorem box27519_0_gram12_checked : box27519_0_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27519_0_gram12_run box27519_0_gram12_left_eq box27519_0_gram12_right_eq box27519_0_gram13_checked box27519_0_gram14_checked

private def box27519_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram11_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_0_gram15_run0 : Option (Grid 12) := box27519_0_gram15_run0Rows.map Grid.ofRows
private theorem box27519_0_gram15_run0_eq : (box27519_0_gram11_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_0_gram15_run0 := by decide +kernel

private theorem box27519_0_gram15_run : box27519_0_gram11_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_0_gram15_run0 :=
  box27519_0_gram15_run0_eq

def box27519_0_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_0_gram15_checked : box27519_0_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box27519_0_gram15_run (by decide +kernel)

def box27519_0_gram11 : Tree 12 := .split 0 0x0 1 9 (155320330264674) box27519_0_gram12 box27519_0_gram15
private theorem box27519_0_gram11_checked : box27519_0_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27519_0_gram11_run box27519_0_gram11_left_eq box27519_0_gram11_right_eq box27519_0_gram12_checked box27519_0_gram15_checked

private def box27519_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_0_gram10_right.bind (run row27519Orientation.signs 3 0xba9595baba95))).map Grid.toRows)
private def box27519_0_gram16_run0 : Option (Grid 12) := box27519_0_gram16_run0Rows.map Grid.ofRows
private theorem box27519_0_gram16_run0_eq : (box27519_0_gram10_right.bind (run row27519Orientation.signs 3 0xba9595baba95)) = box27519_0_gram16_run0 := by decide +kernel

private theorem box27519_0_gram16_run : box27519_0_gram10_right.bind (run row27519Orientation.signs 3 0xba9595baba95) = box27519_0_gram16_run0 :=
  box27519_0_gram16_run0_eq

def box27519_0_gram16 : Tree 12 := .close 3 0xba9595baba95
private theorem box27519_0_gram16_checked : box27519_0_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_0_gram16_run (by decide +kernel)

def box27519_0_gram10 : Tree 12 := .split 2 0x96b198a1 5 9 (-57108494140453) box27519_0_gram11 box27519_0_gram16
private theorem box27519_0_gram10_checked : box27519_0_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27519_0_gram10_run box27519_0_gram10_left_eq box27519_0_gram10_right_eq box27519_0_gram11_checked box27519_0_gram16_checked

def box27519_0_gram8 : Tree 12 := .split 1 0xba95 1 9 (126793617738482) box27519_0_gram9 box27519_0_gram10
private theorem box27519_0_gram8_checked : box27519_0_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_0_gram8_run box27519_0_gram8_left_eq box27519_0_gram8_right_eq box27519_0_gram9_checked box27519_0_gram10_checked

def box27519_0_gram0 : Tree 12 := .split 6 0x91747184b85384a7b16585a4 5 9 (-100607110206996) box27519_0_gram1 box27519_0_gram8
private theorem box27519_0_gram0_checked : box27519_0_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_0_start = true :=
  Tree.checkToFrom_split_eq box27519_0_gram0_run box27519_0_gram0_left_eq box27519_0_gram0_right_eq box27519_0_gram1_checked box27519_0_gram8_checked

def box27519_0 : CoherenceTree 12 := .box box27519_0_gram0

theorem box27519_0_checked : box27519_0.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27519_0_gram0)
    box27519_0_start_eq box27519_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box12.Bounds

/-! # Gram checks for row 17479 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram0_left.bind (run row17479Orientation.signs 1 0xa154))).map Grid.toRows)
private def box17479_12_gram1_run0 : Option (Grid 12) := box17479_12_gram1_run0Rows.map Grid.ofRows
private theorem box17479_12_gram1_run0_eq : (box17479_12_gram0_left.bind (run row17479Orientation.signs 1 0xa154)) = box17479_12_gram1_run0 := by decide +kernel

private theorem box17479_12_gram1_run : box17479_12_gram0_left.bind (run row17479Orientation.signs 1 0xa154) = box17479_12_gram1_run0 :=
  box17479_12_gram1_run0_eq

private def box17479_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram1_run0 0 0 0 5 (115751212583107) false).map Grid.toRows)
private def box17479_12_gram1_left : Option (Grid 12) := box17479_12_gram1_leftRows.map Grid.ofRows
private theorem box17479_12_gram1_left_eq : splitChild? row17479Orientation.signs box17479_12_gram1_run0 0 0 0 5 (115751212583107) false = box17479_12_gram1_left := by decide +kernel

private def box17479_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram1_run0 0 0 0 5 (115751212583107) true).map Grid.toRows)
private def box17479_12_gram1_right : Option (Grid 12) := box17479_12_gram1_rightRows.map Grid.ofRows
private theorem box17479_12_gram1_right_eq : splitChild? row17479Orientation.signs box17479_12_gram1_run0 0 0 0 5 (115751212583107) true = box17479_12_gram1_right := by decide +kernel

private def box17479_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram1_left.bind (run row17479Orientation.signs 1 0xa052))).map Grid.toRows)
private def box17479_12_gram2_run0 : Option (Grid 12) := box17479_12_gram2_run0Rows.map Grid.ofRows
private theorem box17479_12_gram2_run0_eq : (box17479_12_gram1_left.bind (run row17479Orientation.signs 1 0xa052)) = box17479_12_gram2_run0 := by decide +kernel

private theorem box17479_12_gram2_run : box17479_12_gram1_left.bind (run row17479Orientation.signs 1 0xa052) = box17479_12_gram2_run0 :=
  box17479_12_gram2_run0_eq

private def box17479_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram2_run0 0 0 1 5 (75137100611486) false).map Grid.toRows)
private def box17479_12_gram2_left : Option (Grid 12) := box17479_12_gram2_leftRows.map Grid.ofRows
private theorem box17479_12_gram2_left_eq : splitChild? row17479Orientation.signs box17479_12_gram2_run0 0 0 1 5 (75137100611486) false = box17479_12_gram2_left := by decide +kernel

private def box17479_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram2_run0 0 0 1 5 (75137100611486) true).map Grid.toRows)
private def box17479_12_gram2_right : Option (Grid 12) := box17479_12_gram2_rightRows.map Grid.ofRows
private theorem box17479_12_gram2_right_eq : splitChild? row17479Orientation.signs box17479_12_gram2_run0 0 0 1 5 (75137100611486) true = box17479_12_gram2_right := by decide +kernel

private def box17479_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram2_left.bind (run row17479Orientation.signs 11 0xa065a690a051a5b4a1b451b4b154ba51a154b581b541))).map Grid.toRows)
private def box17479_12_gram3_run0 : Option (Grid 12) := box17479_12_gram3_run0Rows.map Grid.ofRows
private theorem box17479_12_gram3_run0_eq : (box17479_12_gram2_left.bind (run row17479Orientation.signs 11 0xa065a690a051a5b4a1b451b4b154ba51a154b581b541)) = box17479_12_gram3_run0 := by decide +kernel

private theorem box17479_12_gram3_run : box17479_12_gram2_left.bind (run row17479Orientation.signs 11 0xa065a690a051a5b4a1b451b4b154ba51a154b581b541) = box17479_12_gram3_run0 :=
  box17479_12_gram3_run0_eq

def box17479_12_gram3 : Tree 12 := .close 11 0xa065a690a051a5b4a1b451b4b154ba51a154b581b541
private theorem box17479_12_gram3_checked : box17479_12_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram3_run (by decide +kernel)

private def box17479_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram2_right.bind (run row17479Orientation.signs 5 0x21303210213032102150))).map Grid.toRows)
private def box17479_12_gram4_run0 : Option (Grid 12) := box17479_12_gram4_run0Rows.map Grid.ofRows
private theorem box17479_12_gram4_run0_eq : (box17479_12_gram2_right.bind (run row17479Orientation.signs 5 0x21303210213032102150)) = box17479_12_gram4_run0 := by decide +kernel

private theorem box17479_12_gram4_run : box17479_12_gram2_right.bind (run row17479Orientation.signs 5 0x21303210213032102150) = box17479_12_gram4_run0 :=
  box17479_12_gram4_run0_eq

private def box17479_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram4_run0 0 0 0 5 (73201915044437) false).map Grid.toRows)
private def box17479_12_gram4_left : Option (Grid 12) := box17479_12_gram4_leftRows.map Grid.ofRows
private theorem box17479_12_gram4_left_eq : splitChild? row17479Orientation.signs box17479_12_gram4_run0 0 0 0 5 (73201915044437) false = box17479_12_gram4_left := by decide +kernel

private def box17479_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram4_run0 0 0 0 5 (73201915044437) true).map Grid.toRows)
private def box17479_12_gram4_right : Option (Grid 12) := box17479_12_gram4_rightRows.map Grid.ofRows
private theorem box17479_12_gram4_right_eq : splitChild? row17479Orientation.signs box17479_12_gram4_run0 0 0 0 5 (73201915044437) true = box17479_12_gram4_right := by decide +kernel

private def box17479_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram4_left.bind (run row17479Orientation.signs 25 0x9361916063106193918390839853635261526052813280325321502195602150213053205120321060525021213032102150))).map Grid.toRows)
private def box17479_12_gram5_run0 : Option (Grid 12) := box17479_12_gram5_run0Rows.map Grid.ofRows
private theorem box17479_12_gram5_run0_eq : (box17479_12_gram4_left.bind (run row17479Orientation.signs 25 0x9361916063106193918390839853635261526052813280325321502195602150213053205120321060525021213032102150)) = box17479_12_gram5_run0 := by decide +kernel

private theorem box17479_12_gram5_run : box17479_12_gram4_left.bind (run row17479Orientation.signs 25 0x9361916063106193918390839853635261526052813280325321502195602150213053205120321060525021213032102150) = box17479_12_gram5_run0 :=
  box17479_12_gram5_run0_eq

def box17479_12_gram5 : Tree 12 := .close 25 0x9361916063106193918390839853635261526052813280325321502195602150213053205120321060525021213032102150
private theorem box17479_12_gram5_checked : box17479_12_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram5_run (by decide +kernel)

private def box17479_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram4_right.bind (run row17479Orientation.signs 3 0x946060524051))).map Grid.toRows)
private def box17479_12_gram6_run0 : Option (Grid 12) := box17479_12_gram6_run0Rows.map Grid.ofRows
private theorem box17479_12_gram6_run0_eq : (box17479_12_gram4_right.bind (run row17479Orientation.signs 3 0x946060524051)) = box17479_12_gram6_run0 := by decide +kernel

private theorem box17479_12_gram6_run : box17479_12_gram4_right.bind (run row17479Orientation.signs 3 0x946060524051) = box17479_12_gram6_run0 :=
  box17479_12_gram6_run0_eq

private def box17479_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram6_run0 0 0 1 5 (97379342164345) false).map Grid.toRows)
private def box17479_12_gram6_left : Option (Grid 12) := box17479_12_gram6_leftRows.map Grid.ofRows
private theorem box17479_12_gram6_left_eq : splitChild? row17479Orientation.signs box17479_12_gram6_run0 0 0 1 5 (97379342164345) false = box17479_12_gram6_left := by decide +kernel

private def box17479_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram6_run0 0 0 1 5 (97379342164345) true).map Grid.toRows)
private def box17479_12_gram6_right : Option (Grid 12) := box17479_12_gram6_rightRows.map Grid.ofRows
private theorem box17479_12_gram6_right_eq : splitChild? row17479Orientation.signs box17479_12_gram6_run0 0 0 1 5 (97379342164345) true = box17479_12_gram6_right := by decide +kernel

private def box17479_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram6_left.bind (run row17479Orientation.signs 6 0x95609540a154b5814051b541))).map Grid.toRows)
private def box17479_12_gram7_run0 : Option (Grid 12) := box17479_12_gram7_run0Rows.map Grid.ofRows
private theorem box17479_12_gram7_run0_eq : (box17479_12_gram6_left.bind (run row17479Orientation.signs 6 0x95609540a154b5814051b541)) = box17479_12_gram7_run0 := by decide +kernel

private theorem box17479_12_gram7_run : box17479_12_gram6_left.bind (run row17479Orientation.signs 6 0x95609540a154b5814051b541) = box17479_12_gram7_run0 :=
  box17479_12_gram7_run0_eq

private def box17479_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram7_run0 0 0 0 5 (94476563813772) false).map Grid.toRows)
private def box17479_12_gram7_left : Option (Grid 12) := box17479_12_gram7_leftRows.map Grid.ofRows
private theorem box17479_12_gram7_left_eq : splitChild? row17479Orientation.signs box17479_12_gram7_run0 0 0 0 5 (94476563813772) false = box17479_12_gram7_left := by decide +kernel

private def box17479_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram7_run0 0 0 0 5 (94476563813772) true).map Grid.toRows)
private def box17479_12_gram7_right : Option (Grid 12) := box17479_12_gram7_rightRows.map Grid.ofRows
private theorem box17479_12_gram7_right_eq : splitChild? row17479Orientation.signs box17479_12_gram7_run0 0 0 0 5 (94476563813772) true = box17479_12_gram7_right := by decide +kernel

private def box17479_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram7_left.bind (run row17479Orientation.signs 32 0xb951b5909560915051b9b598b9a797a5b1a4b054985390539832ba51b9519051923195609750a150915021303210a0957095b9859853905360529560975021505310))).map Grid.toRows)
private def box17479_12_gram8_run0 : Option (Grid 12) := box17479_12_gram8_run0Rows.map Grid.ofRows
private theorem box17479_12_gram8_run0_eq : (box17479_12_gram7_left.bind (run row17479Orientation.signs 32 0xb951b5909560915051b9b598b9a797a5b1a4b054985390539832ba51b9519051923195609750a150915021303210a0957095b9859853905360529560975021505310)) = box17479_12_gram8_run0 := by decide +kernel

private def box17479_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram8_run0.bind (run row17479Orientation.signs 1 0xb951))).map Grid.toRows)
private def box17479_12_gram8_run32 : Option (Grid 12) := box17479_12_gram8_run32Rows.map Grid.ofRows
private theorem box17479_12_gram8_run32_eq : (box17479_12_gram8_run0.bind (run row17479Orientation.signs 1 0xb951)) = box17479_12_gram8_run32 := by decide +kernel

private theorem box17479_12_gram8_run : box17479_12_gram7_left.bind (run row17479Orientation.signs 33 0xb951b5909560915051b9b598b9a797a5b1a4b054985390539832ba51b9519051923195609750a150915021303210a0957095b9859853905360529560975021505310) = box17479_12_gram8_run32 :=
  run_from_eq row17479Orientation.signs 32 1 0xb951b5909560915051b9b598b9a797a5b1a4b054985390539832ba51b9519051923195609750a150915021303210a0957095b9859853905360529560975021505310 box17479_12_gram8_run0_eq (box17479_12_gram8_run32_eq)

def box17479_12_gram8 : Tree 12 := .close 33 0xb951b5909560915051b9b598b9a797a5b1a4b054985390539832ba51b9519051923195609750a150915021303210a0957095b9859853905360529560975021505310
private theorem box17479_12_gram8_checked : box17479_12_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram8_run (by decide +kernel)

private def box17479_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram7_right.bind (run row17479Orientation.signs 12 0x509690655093905195315390956090536052956091505310))).map Grid.toRows)
private def box17479_12_gram9_run0 : Option (Grid 12) := box17479_12_gram9_run0Rows.map Grid.ofRows
private theorem box17479_12_gram9_run0_eq : (box17479_12_gram7_right.bind (run row17479Orientation.signs 12 0x509690655093905195315390956090536052956091505310)) = box17479_12_gram9_run0 := by decide +kernel

private theorem box17479_12_gram9_run : box17479_12_gram7_right.bind (run row17479Orientation.signs 12 0x509690655093905195315390956090536052956091505310) = box17479_12_gram9_run0 :=
  box17479_12_gram9_run0_eq

def box17479_12_gram9 : Tree 12 := .close 12 0x509690655093905195315390956090536052956091505310
private theorem box17479_12_gram9_checked : box17479_12_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram9_run (by decide +kernel)

def box17479_12_gram7 : Tree 12 := .split 6 0x95609540a154b5814051b541 0 5 (94476563813772) box17479_12_gram8 box17479_12_gram9
private theorem box17479_12_gram7_checked : box17479_12_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram7_run box17479_12_gram7_left_eq box17479_12_gram7_right_eq box17479_12_gram8_checked box17479_12_gram9_checked

private def box17479_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram6_right.bind (run row17479Orientation.signs 14 0xb6858651a35097a5a09561529560954021303210b581a05140512150))).map Grid.toRows)
private def box17479_12_gram10_run0 : Option (Grid 12) := box17479_12_gram10_run0Rows.map Grid.ofRows
private theorem box17479_12_gram10_run0_eq : (box17479_12_gram6_right.bind (run row17479Orientation.signs 14 0xb6858651a35097a5a09561529560954021303210b581a05140512150)) = box17479_12_gram10_run0 := by decide +kernel

private theorem box17479_12_gram10_run : box17479_12_gram6_right.bind (run row17479Orientation.signs 14 0xb6858651a35097a5a09561529560954021303210b581a05140512150) = box17479_12_gram10_run0 :=
  box17479_12_gram10_run0_eq

private def box17479_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram10_run0 0 0 0 5 (94476563813772) false).map Grid.toRows)
private def box17479_12_gram10_left : Option (Grid 12) := box17479_12_gram10_leftRows.map Grid.ofRows
private theorem box17479_12_gram10_left_eq : splitChild? row17479Orientation.signs box17479_12_gram10_run0 0 0 0 5 (94476563813772) false = box17479_12_gram10_left := by decide +kernel

private def box17479_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram10_run0 0 0 0 5 (94476563813772) true).map Grid.toRows)
private def box17479_12_gram10_right : Option (Grid 12) := box17479_12_gram10_rightRows.map Grid.ofRows
private theorem box17479_12_gram10_right_eq : splitChild? row17479Orientation.signs box17479_12_gram10_run0 0 0 0 5 (94476563813772) true = box17479_12_gram10_right := by decide +kernel

private def box17479_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram10_left.bind (run row17479Orientation.signs 32 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5a3957195908398539253a2437692ba4281328032425192314321956097506450915071502130321097a5a3957095926542539053605242514051956021505310))).map Grid.toRows)
private def box17479_12_gram11_run0 : Option (Grid 12) := box17479_12_gram11_run0Rows.map Grid.ofRows
private theorem box17479_12_gram11_run0_eq : (box17479_12_gram10_left.bind (run row17479Orientation.signs 32 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5a3957195908398539253a2437692ba4281328032425192314321956097506450915071502130321097a5a3957095926542539053605242514051956021505310)) = box17479_12_gram11_run0 := by decide +kernel

private def box17479_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram11_run0.bind (run row17479Orientation.signs 32 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5))).map Grid.toRows)
private def box17479_12_gram11_run32 : Option (Grid 12) := box17479_12_gram11_run32Rows.map Grid.ofRows
private theorem box17479_12_gram11_run32_eq : (box17479_12_gram11_run0.bind (run row17479Orientation.signs 32 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5)) = box17479_12_gram11_run32 := by decide +kernel

private def box17479_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram11_run32.bind (run row17479Orientation.signs 6 0x5097709697a5a5b4ba43b543))).map Grid.toRows)
private def box17479_12_gram11_run64 : Option (Grid 12) := box17479_12_gram11_run64Rows.map Grid.ofRows
private theorem box17479_12_gram11_run64_eq : (box17479_12_gram11_run32.bind (run row17479Orientation.signs 6 0x5097709697a5a5b4ba43b543)) = box17479_12_gram11_run64 := by decide +kernel

private theorem box17479_12_gram11_run : box17479_12_gram10_left.bind (run row17479Orientation.signs 70 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5a3957195908398539253a2437692ba4281328032425192314321956097506450915071502130321097a5a3957095926542539053605242514051956021505310) = box17479_12_gram11_run64 :=
  run_from_eq row17479Orientation.signs 32 38 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5a3957195908398539253a2437692ba4281328032425192314321956097506450915071502130321097a5a3957095926542539053605242514051956021505310 box17479_12_gram11_run0_eq (run_from_eq row17479Orientation.signs 32 6 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5 box17479_12_gram11_run32_eq (box17479_12_gram11_run64_eq))

def box17479_12_gram11 : Tree 12 := .close 70 0x5097709697a5a5b4ba43b543b3827562ba32b598b9a7b29797a5b3a498537692b982b3827562b942ba329832b581b2719231b32143219560946097507650213071203210b9a7a297b28797a5a3957195908398539253a2437692ba4281328032425192314321956097506450915071502130321097a5a3957095926542539053605242514051956021505310
private theorem box17479_12_gram11_checked : box17479_12_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram11_run (by decide +kernel)

private def box17479_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram10_right.bind (run row17479Orientation.signs 32 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095619390539560631097a5b06461936310619363106193905363528651b641432195609750645042509150615063403210b2874253605240514321425021505310))).map Grid.toRows)
private def box17479_12_gram12_run0 : Option (Grid 12) := box17479_12_gram12_run0Rows.map Grid.ofRows
private theorem box17479_12_gram12_run0_eq : (box17479_12_gram10_right.bind (run row17479Orientation.signs 32 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095619390539560631097a5b06461936310619363106193905363528651b641432195609750645042509150615063403210b2874253605240514321425021505310)) = box17479_12_gram12_run0 := by decide +kernel

private def box17479_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram12_run0.bind (run row17479Orientation.signs 32 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095))).map Grid.toRows)
private def box17479_12_gram12_run32 : Option (Grid 12) := box17479_12_gram12_run32Rows.map Grid.ofRows
private theorem box17479_12_gram12_run32_eq : (box17479_12_gram12_run0.bind (run row17479Orientation.signs 32 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095)) = box17479_12_gram12_run32 := by decide +kernel

private def box17479_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram12_run32.bind (run row17479Orientation.signs 9 0xb9a7b0646193b9839853b643631097a5a095))).map Grid.toRows)
private def box17479_12_gram12_run64 : Option (Grid 12) := box17479_12_gram12_run64Rows.map Grid.ofRows
private theorem box17479_12_gram12_run64_eq : (box17479_12_gram12_run32.bind (run row17479Orientation.signs 9 0xb9a7b0646193b9839853b643631097a5a095)) = box17479_12_gram12_run64 := by decide +kernel

private theorem box17479_12_gram12_run : box17479_12_gram10_right.bind (run row17479Orientation.signs 73 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095619390539560631097a5b06461936310619363106193905363528651b641432195609750645042509150615063403210b2874253605240514321425021505310) = box17479_12_gram12_run64 :=
  run_from_eq row17479Orientation.signs 32 41 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095619390539560631097a5b06461936310619363106193905363528651b641432195609750645042509150615063403210b2874253605240514321425021505310 box17479_12_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 9 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095 box17479_12_gram12_run32_eq (box17479_12_gram12_run64_eq))

private def box17479_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram12_run64 0 0 1 5 (108500462940774) false).map Grid.toRows)
private def box17479_12_gram12_left : Option (Grid 12) := box17479_12_gram12_leftRows.map Grid.ofRows
private theorem box17479_12_gram12_left_eq : splitChild? row17479Orientation.signs box17479_12_gram12_run64 0 0 1 5 (108500462940774) false = box17479_12_gram12_left := by decide +kernel

private def box17479_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram12_run64 0 0 1 5 (108500462940774) true).map Grid.toRows)
private def box17479_12_gram12_right : Option (Grid 12) := box17479_12_gram12_rightRows.map Grid.ofRows
private theorem box17479_12_gram12_right_eq : splitChild? row17479Orientation.signs box17479_12_gram12_run64 0 0 1 5 (108500462940774) true = box17479_12_gram12_right := by decide +kernel

private def box17479_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram12_left.bind (run row17479Orientation.signs 32 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382b5a1b271ba51b9519751905192314321b960956071203210a395a1957195a1752165b3a46193b583425391539053a143b382b271425143217150215063105310))).map Grid.toRows)
private def box17479_12_gram13_run0 : Option (Grid 12) := box17479_12_gram13_run0Rows.map Grid.ofRows
private theorem box17479_12_gram13_run0_eq : (box17479_12_gram12_left.bind (run row17479Orientation.signs 32 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382b5a1b271ba51b9519751905192314321b960956071203210a395a1957195a1752165b3a46193b583425391539053a143b382b271425143217150215063105310)) = box17479_12_gram13_run0 := by decide +kernel

private def box17479_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram13_run0.bind (run row17479Orientation.signs 13 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382))).map Grid.toRows)
private def box17479_12_gram13_run32 : Option (Grid 12) := box17479_12_gram13_run32Rows.map Grid.ofRows
private theorem box17479_12_gram13_run32_eq : (box17479_12_gram13_run0.bind (run row17479Orientation.signs 13 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382)) = box17479_12_gram13_run32 := by decide +kernel

private theorem box17479_12_gram13_run : box17479_12_gram12_left.bind (run row17479Orientation.signs 45 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382b5a1b271ba51b9519751905192314321b960956071203210a395a1957195a1752165b3a46193b583425391539053a143b382b271425143217150215063105310) = box17479_12_gram13_run32 :=
  run_from_eq row17479Orientation.signs 32 13 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382b5a1b271ba51b9519751905192314321b960956071203210a395a1957195a1752165b3a46193b583425391539053a143b382b271425143217150215063105310 box17479_12_gram13_run0_eq (box17479_12_gram13_run32_eq)

def box17479_12_gram13 : Tree 12 := .close 45 0x935195319560915053b8b59797a5a5b4b3a4b58390537592b382b5a1b271ba51b9519751905192314321b960956071203210a395a1957195a1752165b3a46193b583425391539053a143b382b271425143217150215063105310
private theorem box17479_12_gram13_checked : box17479_12_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram13_run (by decide +kernel)

private def box17479_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram12_right.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4b064619390538132b68142514321b690ba6095606450324021306310431032108265a6b4b064619342539053b681865142514051b690a690b960215063105310))).map Grid.toRows)
private def box17479_12_gram14_run0 : Option (Grid 12) := box17479_12_gram14_run0Rows.map Grid.ofRows
private theorem box17479_12_gram14_run0_eq : (box17479_12_gram12_right.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4b064619390538132b68142514321b690ba6095606450324021306310431032108265a6b4b064619342539053b681865142514051b690a690b960215063105310)) = box17479_12_gram14_run0 := by decide +kernel

private def box17479_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram14_run0.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4))).map Grid.toRows)
private def box17479_12_gram14_run32 : Option (Grid 12) := box17479_12_gram14_run32Rows.map Grid.ofRows
private theorem box17479_12_gram14_run32_eq : (box17479_12_gram14_run0.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4)) = box17479_12_gram14_run32 := by decide +kernel

private def box17479_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram14_run32.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5))).map Grid.toRows)
private def box17479_12_gram14_run64 : Option (Grid 12) := box17479_12_gram14_run64Rows.map Grid.ofRows
private theorem box17479_12_gram14_run64_eq : (box17479_12_gram14_run32.bind (run row17479Orientation.signs 32 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5)) = box17479_12_gram14_run64 := by decide +kernel

private def box17479_12_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram14_run64.bind (run row17479Orientation.signs 30 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395))).map Grid.toRows)
private def box17479_12_gram14_run96 : Option (Grid 12) := box17479_12_gram14_run96Rows.map Grid.ofRows
private theorem box17479_12_gram14_run96_eq : (box17479_12_gram14_run64.bind (run row17479Orientation.signs 30 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395)) = box17479_12_gram14_run96 := by decide +kernel

private theorem box17479_12_gram14_run : box17479_12_gram12_right.bind (run row17479Orientation.signs 126 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4b064619390538132b68142514321b690ba6095606450324021306310431032108265a6b4b064619342539053b681865142514051b690a690b960215063105310) = box17479_12_gram14_run96 :=
  run_from_eq row17479Orientation.signs 32 94 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4b064619390538132b68142514321b690ba6095606450324021306310431032108265a6b4b064619342539053b681865142514051b690a690b960215063105310 box17479_12_gram14_run0_eq (run_from_eq row17479Orientation.signs 32 62 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4 box17479_12_gram14_run32_eq (run_from_eq row17479Orientation.signs 32 30 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5 box17479_12_gram14_run64_eq (box17479_12_gram14_run96_eq)))

def box17479_12_gram14 : Tree 12 := .close 126 0x312032b821b8b29797a59265a5b4b3a4b1a4b5a38193b583b9539853ba4398b27592b382432195609750915032402130a1b7b9a7b2a7a29797a5a395a19571959265826586b4a5b4b6a4b3a4b1a4ba64b5839053b543a2437592b382b681425192314321a690ba6095609750a150715032402130a0b7b2a7a09697a5a395a1959265a6b4b3a4a164b06461939053a2437592615284328132b681425192314321a690ba60956097509150324021306310a0b7a09697a5a3959265a6b4b064619390538132b68142514321b690ba6095606450324021306310431032108265a6b4b064619342539053b681865142514051b690a690b960215063105310
private theorem box17479_12_gram14_checked : box17479_12_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram14_run (by decide +kernel)

def box17479_12_gram12 : Tree 12 := .split 73 0xb9a7b0646193b9839853b643631097a5a095a0759265b3a46193b3829832b681b271ba6095609750925071506310a3957195709561939053b072b681a690956097506310a07561937150631097a5a0957095619390539560631097a5b06461936310619363106193905363528651b641432195609750645042509150615063403210b2874253605240514321425021505310 1 5 (108500462940774) box17479_12_gram13 box17479_12_gram14
private theorem box17479_12_gram12_checked : box17479_12_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram12_run box17479_12_gram12_left_eq box17479_12_gram12_right_eq box17479_12_gram13_checked box17479_12_gram14_checked

def box17479_12_gram10 : Tree 12 := .split 14 0xb6858651a35097a5a09561529560954021303210b581a05140512150 0 5 (94476563813772) box17479_12_gram11 box17479_12_gram12
private theorem box17479_12_gram10_checked : box17479_12_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram10_run box17479_12_gram10_left_eq box17479_12_gram10_right_eq box17479_12_gram11_checked box17479_12_gram12_checked

def box17479_12_gram6 : Tree 12 := .split 3 0x946060524051 1 5 (97379342164345) box17479_12_gram7 box17479_12_gram10
private theorem box17479_12_gram6_checked : box17479_12_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram6_run box17479_12_gram6_left_eq box17479_12_gram6_right_eq box17479_12_gram7_checked box17479_12_gram10_checked

def box17479_12_gram4 : Tree 12 := .split 5 0x21303210213032102150 0 5 (73201915044437) box17479_12_gram5 box17479_12_gram6
private theorem box17479_12_gram4_checked : box17479_12_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram4_run box17479_12_gram4_left_eq box17479_12_gram4_right_eq box17479_12_gram5_checked box17479_12_gram6_checked

def box17479_12_gram2 : Tree 12 := .split 1 0xa052 1 5 (75137100611486) box17479_12_gram3 box17479_12_gram4
private theorem box17479_12_gram2_checked : box17479_12_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram2_run box17479_12_gram2_left_eq box17479_12_gram2_right_eq box17479_12_gram3_checked box17479_12_gram4_checked

private def box17479_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram1_right.bind (run row17479Orientation.signs 2 0x40314051))).map Grid.toRows)
private def box17479_12_gram15_run0 : Option (Grid 12) := box17479_12_gram15_run0Rows.map Grid.ofRows
private theorem box17479_12_gram15_run0_eq : (box17479_12_gram1_right.bind (run row17479Orientation.signs 2 0x40314051)) = box17479_12_gram15_run0 := by decide +kernel

private theorem box17479_12_gram15_run : box17479_12_gram1_right.bind (run row17479Orientation.signs 2 0x40314051) = box17479_12_gram15_run0 :=
  box17479_12_gram15_run0_eq

private def box17479_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram15_run0 0 0 1 5 (75137100611486) false).map Grid.toRows)
private def box17479_12_gram15_left : Option (Grid 12) := box17479_12_gram15_leftRows.map Grid.ofRows
private theorem box17479_12_gram15_left_eq : splitChild? row17479Orientation.signs box17479_12_gram15_run0 0 0 1 5 (75137100611486) false = box17479_12_gram15_left := by decide +kernel

private def box17479_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram15_run0 0 0 1 5 (75137100611486) true).map Grid.toRows)
private def box17479_12_gram15_right : Option (Grid 12) := box17479_12_gram15_rightRows.map Grid.ofRows
private theorem box17479_12_gram15_right_eq : splitChild? row17479Orientation.signs box17479_12_gram15_run0 0 0 1 5 (75137100611486) true = box17479_12_gram15_right := by decide +kernel

private def box17479_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram15_left.bind (run row17479Orientation.signs 5 0x40314310405140314310))).map Grid.toRows)
private def box17479_12_gram16_run0 : Option (Grid 12) := box17479_12_gram16_run0Rows.map Grid.ofRows
private theorem box17479_12_gram16_run0_eq : (box17479_12_gram15_left.bind (run row17479Orientation.signs 5 0x40314310405140314310)) = box17479_12_gram16_run0 := by decide +kernel

private theorem box17479_12_gram16_run : box17479_12_gram15_left.bind (run row17479Orientation.signs 5 0x40314310405140314310) = box17479_12_gram16_run0 :=
  box17479_12_gram16_run0_eq

def box17479_12_gram16 : Tree 12 := .close 5 0x40314310405140314310
private theorem box17479_12_gram16_checked : box17479_12_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram16_run (by decide +kernel)

private def box17479_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram15_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310405140314310))).map Grid.toRows)
private def box17479_12_gram17_run0 : Option (Grid 12) := box17479_12_gram17_run0Rows.map Grid.ofRows
private theorem box17479_12_gram17_run0_eq : (box17479_12_gram15_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310405140314310)) = box17479_12_gram17_run0 := by decide +kernel

private theorem box17479_12_gram17_run : box17479_12_gram15_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310405140314310) = box17479_12_gram17_run0 :=
  box17479_12_gram17_run0_eq

private def box17479_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram17_run0 0 0 0 5 (149554197303947) false).map Grid.toRows)
private def box17479_12_gram17_left : Option (Grid 12) := box17479_12_gram17_leftRows.map Grid.ofRows
private theorem box17479_12_gram17_left_eq : splitChild? row17479Orientation.signs box17479_12_gram17_run0 0 0 0 5 (149554197303947) false = box17479_12_gram17_left := by decide +kernel

private def box17479_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram17_run0 0 0 0 5 (149554197303947) true).map Grid.toRows)
private def box17479_12_gram17_right : Option (Grid 12) := box17479_12_gram17_rightRows.map Grid.ofRows
private theorem box17479_12_gram17_right_eq : splitChild? row17479Orientation.signs box17479_12_gram17_run0 0 0 0 5 (149554197303947) true = box17479_12_gram17_right := by decide +kernel

private def box17479_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram17_left.bind (run row17479Orientation.signs 8 0x95609540403194606152605253104310))).map Grid.toRows)
private def box17479_12_gram18_run0 : Option (Grid 12) := box17479_12_gram18_run0Rows.map Grid.ofRows
private theorem box17479_12_gram18_run0_eq : (box17479_12_gram17_left.bind (run row17479Orientation.signs 8 0x95609540403194606152605253104310)) = box17479_12_gram18_run0 := by decide +kernel

private theorem box17479_12_gram18_run : box17479_12_gram17_left.bind (run row17479Orientation.signs 8 0x95609540403194606152605253104310) = box17479_12_gram18_run0 :=
  box17479_12_gram18_run0_eq

private def box17479_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram18_run0 0 0 1 5 (97379342164345) false).map Grid.toRows)
private def box17479_12_gram18_left : Option (Grid 12) := box17479_12_gram18_leftRows.map Grid.ofRows
private theorem box17479_12_gram18_left_eq : splitChild? row17479Orientation.signs box17479_12_gram18_run0 0 0 1 5 (97379342164345) false = box17479_12_gram18_left := by decide +kernel

private def box17479_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram18_run0 0 0 1 5 (97379342164345) true).map Grid.toRows)
private def box17479_12_gram18_right : Option (Grid 12) := box17479_12_gram18_rightRows.map Grid.ofRows
private theorem box17479_12_gram18_right_eq : splitChild? row17479Orientation.signs box17479_12_gram18_run0 0 0 1 5 (97379342164345) true = box17479_12_gram18_right := by decide +kernel

private def box17479_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram18_left.bind (run row17479Orientation.signs 5 0x90529520926595319150))).map Grid.toRows)
private def box17479_12_gram19_run0 : Option (Grid 12) := box17479_12_gram19_run0Rows.map Grid.ofRows
private theorem box17479_12_gram19_run0_eq : (box17479_12_gram18_left.bind (run row17479Orientation.signs 5 0x90529520926595319150)) = box17479_12_gram19_run0 := by decide +kernel

private theorem box17479_12_gram19_run : box17479_12_gram18_left.bind (run row17479Orientation.signs 5 0x90529520926595319150) = box17479_12_gram19_run0 :=
  box17479_12_gram19_run0_eq

def box17479_12_gram19 : Tree 12 := .close 5 0x90529520926595319150
private theorem box17479_12_gram19_checked : box17479_12_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram19_run (by decide +kernel)

private def box17479_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram18_right.bind (run row17479Orientation.signs 16 0x40314250431040314310403143104031431040314310b685b581865140516150))).map Grid.toRows)
private def box17479_12_gram20_run0 : Option (Grid 12) := box17479_12_gram20_run0Rows.map Grid.ofRows
private theorem box17479_12_gram20_run0_eq : (box17479_12_gram18_right.bind (run row17479Orientation.signs 16 0x40314250431040314310403143104031431040314310b685b581865140516150)) = box17479_12_gram20_run0 := by decide +kernel

private theorem box17479_12_gram20_run : box17479_12_gram18_right.bind (run row17479Orientation.signs 16 0x40314250431040314310403143104031431040314310b685b581865140516150) = box17479_12_gram20_run0 :=
  box17479_12_gram20_run0_eq

private def box17479_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram20_run0 0 0 0 5 (132652704943527) false).map Grid.toRows)
private def box17479_12_gram20_left : Option (Grid 12) := box17479_12_gram20_leftRows.map Grid.ofRows
private theorem box17479_12_gram20_left_eq : splitChild? row17479Orientation.signs box17479_12_gram20_run0 0 0 0 5 (132652704943527) false = box17479_12_gram20_left := by decide +kernel

private def box17479_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_12_gram20_run0 0 0 0 5 (132652704943527) true).map Grid.toRows)
private def box17479_12_gram20_right : Option (Grid 12) := box17479_12_gram20_rightRows.map Grid.ofRows
private theorem box17479_12_gram20_right_eq : splitChild? row17479Orientation.signs box17479_12_gram20_run0 0 0 0 5 (132652704943527) true = box17479_12_gram20_right := by decide +kernel

private def box17479_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram20_left.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5a3957095926561939053a543403143219560425061503240631097a5a39580656193425390536352615260524031432195604250915021506340324053104310))).map Grid.toRows)
private def box17479_12_gram21_run0 : Option (Grid 12) := box17479_12_gram21_run0Rows.map Grid.ofRows
private theorem box17479_12_gram21_run0_eq : (box17479_12_gram20_left.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5a3957095926561939053a543403143219560425061503240631097a5a39580656193425390536352615260524031432195604250915021506340324053104310)) = box17479_12_gram21_run0 := by decide +kernel

private def box17479_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram21_run0.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5))).map Grid.toRows)
private def box17479_12_gram21_run32 : Option (Grid 12) := box17479_12_gram21_run32Rows.map Grid.ofRows
private theorem box17479_12_gram21_run32_eq : (box17479_12_gram21_run0.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5)) = box17479_12_gram21_run32 := by decide +kernel

private def box17479_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram21_run32.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b681432198609560))).map Grid.toRows)
private def box17479_12_gram21_run64 : Option (Grid 12) := box17479_12_gram21_run64Rows.map Grid.ofRows
private theorem box17479_12_gram21_run64_eq : (box17479_12_gram21_run32.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b681432198609560)) = box17479_12_gram21_run64 := by decide +kernel

private def box17479_12_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram21_run64.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193))).map Grid.toRows)
private def box17479_12_gram21_run96 : Option (Grid 12) := box17479_12_gram21_run96Rows.map Grid.ofRows
private theorem box17479_12_gram21_run96_eq : (box17479_12_gram21_run64.bind (run row17479Orientation.signs 32 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193)) = box17479_12_gram21_run96 := by decide +kernel

private def box17479_12_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram21_run96.bind (run row17479Orientation.signs 12 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3))).map Grid.toRows)
private def box17479_12_gram21_run128 : Option (Grid 12) := box17479_12_gram21_run128Rows.map Grid.ofRows
private theorem box17479_12_gram21_run128_eq : (box17479_12_gram21_run96.bind (run row17479Orientation.signs 12 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3)) = box17479_12_gram21_run128 := by decide +kernel

private theorem box17479_12_gram21_run : box17479_12_gram20_left.bind (run row17479Orientation.signs 140 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5a3957095926561939053a543403143219560425061503240631097a5a39580656193425390536352615260524031432195604250915021506340324053104310) = box17479_12_gram21_run128 :=
  run_from_eq row17479Orientation.signs 32 108 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5a3957095926561939053a543403143219560425061503240631097a5a39580656193425390536352615260524031432195604250915021506340324053104310 box17479_12_gram21_run0_eq (run_from_eq row17479Orientation.signs 32 76 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5 box17479_12_gram21_run32_eq (run_from_eq row17479Orientation.signs 32 44 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b681432198609560 box17479_12_gram21_run64_eq (run_from_eq row17479Orientation.signs 32 12 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193 box17479_12_gram21_run96_eq (box17479_12_gram21_run128_eq))))

def box17479_12_gram21 : Tree 12 := .close 140 0xa08770a6a09680a5a095a685a075a865a8b4a5b484b3b5a3ba43b543a54384b276927592b3826052843287b1b271506176514251923187214321a69051609750425071205310321097a5a3957195a0752165b3a4b1a46193a5437592ba614051923140314321a6909560516081306310321097a5a395a195a0957095a175a075926521656193519380939053a5437592b6814321986095609750925042509150715032408610631097a571a5a395a195a09570959265619391539053a543a1437592985240314321956097509250425071503240631097a5a3957095926561939053a543403143219560425061503240631097a5a39580656193425390536352615260524031432195604250915021506340324053104310
private theorem box17479_12_gram21_checked : box17479_12_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box17479_12_gram21_run (by decide +kernel)

private def box17479_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram20_right.bind (run row17479Orientation.signs 8 0x95209510905292659531956091505310))).map Grid.toRows)
private def box17479_12_gram22_run0 : Option (Grid 12) := box17479_12_gram22_run0Rows.map Grid.ofRows
private theorem box17479_12_gram22_run0_eq : (box17479_12_gram20_right.bind (run row17479Orientation.signs 8 0x95209510905292659531956091505310)) = box17479_12_gram22_run0 := by decide +kernel

private theorem box17479_12_gram22_run : box17479_12_gram20_right.bind (run row17479Orientation.signs 8 0x95209510905292659531956091505310) = box17479_12_gram22_run0 :=
  box17479_12_gram22_run0_eq

def box17479_12_gram22 : Tree 12 := .close 8 0x95209510905292659531956091505310
private theorem box17479_12_gram22_checked : box17479_12_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram22_run (by decide +kernel)

def box17479_12_gram20 : Tree 12 := .split 16 0x40314250431040314310403143104031431040314310b685b581865140516150 0 5 (132652704943527) box17479_12_gram21 box17479_12_gram22
private theorem box17479_12_gram20_checked : box17479_12_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram20_run box17479_12_gram20_left_eq box17479_12_gram20_right_eq box17479_12_gram21_checked box17479_12_gram22_checked

def box17479_12_gram18 : Tree 12 := .split 8 0x95609540403194606152605253104310 1 5 (97379342164345) box17479_12_gram19 box17479_12_gram20
private theorem box17479_12_gram18_checked : box17479_12_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram18_run box17479_12_gram18_left_eq box17479_12_gram18_right_eq box17479_12_gram19_checked box17479_12_gram20_checked

private def box17479_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_12_gram17_right.bind (run row17479Orientation.signs 19 0x9065956260525041403192409530943043109265405395435041403194604350425095305310))).map Grid.toRows)
private def box17479_12_gram23_run0 : Option (Grid 12) := box17479_12_gram23_run0Rows.map Grid.ofRows
private theorem box17479_12_gram23_run0_eq : (box17479_12_gram17_right.bind (run row17479Orientation.signs 19 0x9065956260525041403192409530943043109265405395435041403194604350425095305310)) = box17479_12_gram23_run0 := by decide +kernel

private theorem box17479_12_gram23_run : box17479_12_gram17_right.bind (run row17479Orientation.signs 19 0x9065956260525041403192409530943043109265405395435041403194604350425095305310) = box17479_12_gram23_run0 :=
  box17479_12_gram23_run0_eq

def box17479_12_gram23 : Tree 12 := .close 19 0x9065956260525041403192409530943043109265405395435041403194604350425095305310
private theorem box17479_12_gram23_checked : box17479_12_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box17479_12_gram23_run (by decide +kernel)

def box17479_12_gram17 : Tree 12 := .split 9 0x605250414031431040314310405140314310 0 5 (149554197303947) box17479_12_gram18 box17479_12_gram23
private theorem box17479_12_gram17_checked : box17479_12_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram17_run box17479_12_gram17_left_eq box17479_12_gram17_right_eq box17479_12_gram18_checked box17479_12_gram23_checked

def box17479_12_gram15 : Tree 12 := .split 2 0x40314051 1 5 (75137100611486) box17479_12_gram16 box17479_12_gram17
private theorem box17479_12_gram15_checked : box17479_12_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_12_gram15_run box17479_12_gram15_left_eq box17479_12_gram15_right_eq box17479_12_gram16_checked box17479_12_gram17_checked

def box17479_12_gram1 : Tree 12 := .split 1 0xa154 0 5 (115751212583107) box17479_12_gram2 box17479_12_gram15
theorem box17479_12_gram1_checked : box17479_12_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_12_gram1_run box17479_12_gram1_left_eq box17479_12_gram1_right_eq box17479_12_gram2_checked box17479_12_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

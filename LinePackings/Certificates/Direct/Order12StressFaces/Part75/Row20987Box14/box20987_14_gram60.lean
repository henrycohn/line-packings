module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.Bounds

/-! # Gram checks for row 20987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_14_gram60_run : box20987_14_gram50_right.bind (run row20987Orientation.signs 0 0x0) = box20987_14_gram50_right :=
  run_from_zero row20987Orientation.signs 0 box20987_14_gram50_right

private def box20987_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram50_right 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20987_14_gram60_left : Option (Grid 12) := box20987_14_gram60_leftRows.map Grid.ofRows
private theorem box20987_14_gram60_left_eq : splitChild? row20987Orientation.signs box20987_14_gram50_right 0 0 0 7 (104786611511271) false = box20987_14_gram60_left := by decide +kernel

private def box20987_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram50_right 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20987_14_gram60_right : Option (Grid 12) := box20987_14_gram60_rightRows.map Grid.ofRows
private theorem box20987_14_gram60_right_eq : splitChild? row20987Orientation.signs box20987_14_gram50_right 0 0 0 7 (104786611511271) true = box20987_14_gram60_right := by decide +kernel

private def box20987_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram60_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130))).map Grid.toRows)
private def box20987_14_gram61_run0 : Option (Grid 12) := box20987_14_gram61_run0Rows.map Grid.ofRows
private theorem box20987_14_gram61_run0_eq : (box20987_14_gram60_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130)) = box20987_14_gram61_run0 := by decide +kernel

private theorem box20987_14_gram61_run : box20987_14_gram60_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130) = box20987_14_gram61_run0 :=
  box20987_14_gram61_run0_eq

def box20987_14_gram61 : Tree 12 := .close 8 0x7540541050b750737541734071407130
private theorem box20987_14_gram61_checked : box20987_14_gram61.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram61_run (by decide +kernel)

private def box20987_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram60_right.bind (run row20987Orientation.signs 20 0x502171402130b375b1757532b2703270875370323270736470323270634060727032327076407320))).map Grid.toRows)
private def box20987_14_gram62_run0 : Option (Grid 12) := box20987_14_gram62_run0Rows.map Grid.ofRows
private theorem box20987_14_gram62_run0_eq : (box20987_14_gram60_right.bind (run row20987Orientation.signs 20 0x502171402130b375b1757532b2703270875370323270736470323270634060727032327076407320)) = box20987_14_gram62_run0 := by decide +kernel

private theorem box20987_14_gram62_run : box20987_14_gram60_right.bind (run row20987Orientation.signs 20 0x502171402130b375b1757532b2703270875370323270736470323270634060727032327076407320) = box20987_14_gram62_run0 :=
  box20987_14_gram62_run0_eq

private def box20987_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram62_run0 0 0 0 11 (192662909777960) false).map Grid.toRows)
private def box20987_14_gram62_left : Option (Grid 12) := box20987_14_gram62_leftRows.map Grid.ofRows
private theorem box20987_14_gram62_left_eq : splitChild? row20987Orientation.signs box20987_14_gram62_run0 0 0 0 11 (192662909777960) false = box20987_14_gram62_left := by decide +kernel

private def box20987_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram62_run0 0 0 0 11 (192662909777960) true).map Grid.toRows)
private def box20987_14_gram62_right : Option (Grid 12) := box20987_14_gram62_rightRows.map Grid.ofRows
private theorem box20987_14_gram62_right_eq : splitChild? row20987Orientation.signs box20987_14_gram62_run0 0 0 0 11 (192662909777960) true = box20987_14_gram62_right := by decide +kernel

private def box20987_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram62_left.bind (run row20987Orientation.signs 25 0xb38791739253703287b1b13093b882b7b38787b1987132b0b230b130b38793b697b592b591b5b67287b1b130b520b320b270))).map Grid.toRows)
private def box20987_14_gram63_run0 : Option (Grid 12) := box20987_14_gram63_run0Rows.map Grid.ofRows
private theorem box20987_14_gram63_run0_eq : (box20987_14_gram62_left.bind (run row20987Orientation.signs 25 0xb38791739253703287b1b13093b882b7b38787b1987132b0b230b130b38793b697b592b591b5b67287b1b130b520b320b270)) = box20987_14_gram63_run0 := by decide +kernel

private theorem box20987_14_gram63_run : box20987_14_gram62_left.bind (run row20987Orientation.signs 25 0xb38791739253703287b1b13093b882b7b38787b1987132b0b230b130b38793b697b592b591b5b67287b1b130b520b320b270) = box20987_14_gram63_run0 :=
  box20987_14_gram63_run0_eq

private def box20987_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram63_run0 0 0 0 7 (115949265934481) false).map Grid.toRows)
private def box20987_14_gram63_left : Option (Grid 12) := box20987_14_gram63_leftRows.map Grid.ofRows
private theorem box20987_14_gram63_left_eq : splitChild? row20987Orientation.signs box20987_14_gram63_run0 0 0 0 7 (115949265934481) false = box20987_14_gram63_left := by decide +kernel

private def box20987_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram63_run0 0 0 0 7 (115949265934481) true).map Grid.toRows)
private def box20987_14_gram63_right : Option (Grid 12) := box20987_14_gram63_rightRows.map Grid.ofRows
private theorem box20987_14_gram63_right_eq : splitChild? row20987Orientation.signs box20987_14_gram63_run0 0 0 0 7 (115949265934481) true = box20987_14_gram63_right := by decide +kernel

private def box20987_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram63_left.bind (run row20987Orientation.signs 19 0x87b1874071408430813070b880b7807387b1b130b1758173753287b1b3703270734071407130))).map Grid.toRows)
private def box20987_14_gram64_run0 : Option (Grid 12) := box20987_14_gram64_run0Rows.map Grid.ofRows
private theorem box20987_14_gram64_run0_eq : (box20987_14_gram63_left.bind (run row20987Orientation.signs 19 0x87b1874071408430813070b880b7807387b1b130b1758173753287b1b3703270734071407130)) = box20987_14_gram64_run0 := by decide +kernel

private theorem box20987_14_gram64_run : box20987_14_gram63_left.bind (run row20987Orientation.signs 19 0x87b1874071408430813070b880b7807387b1b130b1758173753287b1b3703270734071407130) = box20987_14_gram64_run0 :=
  box20987_14_gram64_run0_eq

def box20987_14_gram64 : Tree 12 := .close 19 0x87b1874071408430813070b880b7807387b1b130b1758173753287b1b3703270734071407130
private theorem box20987_14_gram64_checked : box20987_14_gram64.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram64_run (by decide +kernel)

private def box20987_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram63_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640714061408430b230b1302130321093b880b7b38781732173807392537143607298327532703287b182b1937182b0b370b270327076407140b130713021307320))).map Grid.toRows)
private def box20987_14_gram65_run0 : Option (Grid 12) := box20987_14_gram65_run0Rows.map Grid.ofRows
private theorem box20987_14_gram65_run0_eq : (box20987_14_gram63_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640714061408430b230b1302130321093b880b7b38781732173807392537143607298327532703287b182b1937182b0b370b270327076407140b130713021307320)) = box20987_14_gram65_run0 := by decide +kernel

private def box20987_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram65_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640))).map Grid.toRows)
private def box20987_14_gram65_run32 : Option (Grid 12) := box20987_14_gram65_run32Rows.map Grid.ofRows
private theorem box20987_14_gram65_run32_eq : (box20987_14_gram65_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640)) = box20987_14_gram65_run32 := by decide +kernel

private def box20987_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram65_run32.bind (run row20987Orientation.signs 27 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410))).map Grid.toRows)
private def box20987_14_gram65_run64 : Option (Grid 12) := box20987_14_gram65_run64Rows.map Grid.ofRows
private theorem box20987_14_gram65_run64_eq : (box20987_14_gram65_run32.bind (run row20987Orientation.signs 27 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410)) = box20987_14_gram65_run64 := by decide +kernel

private theorem box20987_14_gram65_run : box20987_14_gram63_right.bind (run row20987Orientation.signs 91 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640714061408430b230b1302130321093b880b7b38781732173807392537143607298327532703287b182b1937182b0b370b270327076407140b130713021307320) = box20987_14_gram65_run64 :=
  run_from_eq row20987Orientation.signs 32 59 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640714061408430b230b1302130321093b880b7b38781732173807392537143607298327532703287b182b1937182b0b370b270327076407140b130713021307320 box20987_14_gram65_run0_eq (run_from_eq row20987Orientation.signs 32 27 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640 box20987_14_gram65_run32_eq (box20987_14_gram65_run64_eq))

def box20987_14_gram65 : Tree 12 := .close 91 0x71a6a176a195a785a58487b38573847391737182b372a76297328732753287b154b1537193217140b4308430b230b1302130b3205410321085b993b8a29882b780b750b7b387b287a48697b591b58473827381732173807392539832b5327532703287b186b182b1537193215021b670b37032708640714061408430b230b1302130321093b880b7b38781732173807392537143607298327532703287b182b1937182b0b370b270327076407140b130713021307320
private theorem box20987_14_gram65_checked : box20987_14_gram65.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box20987_14_gram65_run (by decide +kernel)

def box20987_14_gram63 : Tree 12 := .split 25 0xb38791739253703287b1b13093b882b7b38787b1987132b0b230b130b38793b697b592b591b5b67287b1b130b520b320b270 0 7 (115949265934481) box20987_14_gram64 box20987_14_gram65
private theorem box20987_14_gram63_checked : box20987_14_gram63.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box20987_14_gram63_run box20987_14_gram63_left_eq box20987_14_gram63_right_eq box20987_14_gram64_checked box20987_14_gram65_checked

private def box20987_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram62_right.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58732b53285b182b1b251b230b1302130b320321085b982b7b38787b521b5b175b5327532713285b1b251b230b1302130b520b320321085b9b38721b58573b53287b1b25182b0b230b130b320))).map Grid.toRows)
private def box20987_14_gram66_run0 : Option (Grid 12) := box20987_14_gram66_run0Rows.map Grid.ofRows
private theorem box20987_14_gram66_run0_eq : (box20987_14_gram62_right.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58732b53285b182b1b251b230b1302130b320321085b982b7b38787b521b5b175b5327532713285b1b251b230b1302130b520b320321085b9b38721b58573b53287b1b25182b0b230b130b320)) = box20987_14_gram66_run0 := by decide +kernel

private def box20987_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram66_run0.bind (run row20987Orientation.signs 10 0x32b882b7b28787b58732b53285b182b1b251b230))).map Grid.toRows)
private def box20987_14_gram66_run32 : Option (Grid 12) := box20987_14_gram66_run32Rows.map Grid.ofRows
private theorem box20987_14_gram66_run32_eq : (box20987_14_gram66_run0.bind (run row20987Orientation.signs 10 0x32b882b7b28787b58732b53285b182b1b251b230)) = box20987_14_gram66_run32 := by decide +kernel

private theorem box20987_14_gram66_run : box20987_14_gram62_right.bind (run row20987Orientation.signs 42 0x32b882b7b28787b58732b53285b182b1b251b230b1302130b320321085b982b7b38787b521b5b175b5327532713285b1b251b230b1302130b520b320321085b9b38721b58573b53287b1b25182b0b230b130b320) = box20987_14_gram66_run32 :=
  run_from_eq row20987Orientation.signs 32 10 0x32b882b7b28787b58732b53285b182b1b251b230b1302130b320321085b982b7b38787b521b5b175b5327532713285b1b251b230b1302130b520b320321085b9b38721b58573b53287b1b25182b0b230b130b320 box20987_14_gram66_run0_eq (box20987_14_gram66_run32_eq)

def box20987_14_gram66 : Tree 12 := .close 42 0x32b882b7b28787b58732b53285b182b1b251b230b1302130b320321085b982b7b38787b521b5b175b5327532713285b1b251b230b1302130b520b320321085b9b38721b58573b53287b1b25182b0b230b130b320
private theorem box20987_14_gram66_checked : box20987_14_gram66.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box20987_14_gram66_run (by decide +kernel)

def box20987_14_gram62 : Tree 12 := .split 20 0x502171402130b375b1757532b2703270875370323270736470323270634060727032327076407320 0 11 (192662909777960) box20987_14_gram63 box20987_14_gram66
private theorem box20987_14_gram62_checked : box20987_14_gram62.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram62_run box20987_14_gram62_left_eq box20987_14_gram62_right_eq box20987_14_gram63_checked box20987_14_gram66_checked

def box20987_14_gram60 : Tree 12 := .split 0 0x0 0 7 (104786611511271) box20987_14_gram61 box20987_14_gram62
theorem box20987_14_gram60_checked : box20987_14_gram60.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram60_run box20987_14_gram60_left_eq box20987_14_gram60_right_eq box20987_14_gram61_checked box20987_14_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

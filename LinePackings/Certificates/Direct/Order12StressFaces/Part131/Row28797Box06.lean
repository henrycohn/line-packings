module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box28797_6_start : Option (Grid 12) := box28797_6_startRows.map Grid.ofRows
private theorem box28797_6_start_eq : (some (angleStart row28797Pattern row28797Cuts (209329421742506, 209698857649439))) = box28797_6_start := by decide +kernel

private def box28797_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_start.bind (run row28797Orientation.signs 25 0x4231321021909273928132812190947052109273907391435043548192814281328154612190947092702170734092407130))).map Grid.toRows)
private def box28797_6_gram0_run0 : Option (Grid 12) := box28797_6_gram0_run0Rows.map Grid.ofRows
private theorem box28797_6_gram0_run0_eq : (box28797_6_start.bind (run row28797Orientation.signs 25 0x4231321021909273928132812190947052109273907391435043548192814281328154612190947092702170734092407130)) = box28797_6_gram0_run0 := by decide +kernel

private theorem box28797_6_gram0_run : box28797_6_start.bind (run row28797Orientation.signs 25 0x4231321021909273928132812190947052109273907391435043548192814281328154612190947092702170734092407130) = box28797_6_gram0_run0 :=
  box28797_6_gram0_run0_eq

private def box28797_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_6_gram0_run0 0 0 2 4 (-94228559002220) false).map Grid.toRows)
private def box28797_6_gram0_left : Option (Grid 12) := box28797_6_gram0_leftRows.map Grid.ofRows
private theorem box28797_6_gram0_left_eq : splitChild? row28797Orientation.signs box28797_6_gram0_run0 0 0 2 4 (-94228559002220) false = box28797_6_gram0_left := by decide +kernel

private def box28797_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_6_gram0_run0 0 0 2 4 (-94228559002220) true).map Grid.toRows)
private def box28797_6_gram0_right : Option (Grid 12) := box28797_6_gram0_rightRows.map Grid.ofRows
private theorem box28797_6_gram0_right_eq : splitChild? row28797Orientation.signs box28797_6_gram0_run0 0 0 2 4 (-94228559002220) true = box28797_6_gram0_right := by decide +kernel

private def box28797_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram0_left.bind (run row28797Orientation.signs 3 0x84935281a284))).map Grid.toRows)
private def box28797_6_gram1_run0 : Option (Grid 12) := box28797_6_gram1_run0Rows.map Grid.ofRows
private theorem box28797_6_gram1_run0_eq : (box28797_6_gram0_left.bind (run row28797Orientation.signs 3 0x84935281a284)) = box28797_6_gram1_run0 := by decide +kernel

private theorem box28797_6_gram1_run : box28797_6_gram0_left.bind (run row28797Orientation.signs 3 0x84935281a284) = box28797_6_gram1_run0 :=
  box28797_6_gram1_run0_eq

private def box28797_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_6_gram1_run0 0 0 2 4 (-112193132586222) false).map Grid.toRows)
private def box28797_6_gram1_left : Option (Grid 12) := box28797_6_gram1_leftRows.map Grid.ofRows
private theorem box28797_6_gram1_left_eq : splitChild? row28797Orientation.signs box28797_6_gram1_run0 0 0 2 4 (-112193132586222) false = box28797_6_gram1_left := by decide +kernel

private def box28797_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_6_gram1_run0 0 0 2 4 (-112193132586222) true).map Grid.toRows)
private def box28797_6_gram1_right : Option (Grid 12) := box28797_6_gram1_rightRows.map Grid.ofRows
private theorem box28797_6_gram1_right_eq : splitChild? row28797Orientation.signs box28797_6_gram1_run0 0 0 2 4 (-112193132586222) true = box28797_6_gram1_right := by decide +kernel

private def box28797_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram1_left.bind (run row28797Orientation.signs 32 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a29196816581548192814281874186219521532194709840714084308130a497a186a684a28452842184617491437192a0827082a6728672874276428142804287409240324071408420))).map Grid.toRows)
private def box28797_6_gram2_run0 : Option (Grid 12) := box28797_6_gram2_run0Rows.map Grid.ofRows
private theorem box28797_6_gram2_run0_eq : (box28797_6_gram1_left.bind (run row28797Orientation.signs 32 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a29196816581548192814281874186219521532194709840714084308130a497a186a684a28452842184617491437192a0827082a6728672874276428142804287409240324071408420)) = box28797_6_gram2_run0 := by decide +kernel

private def box28797_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram2_run0.bind (run row28797Orientation.signs 32 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a2919681658154819281))).map Grid.toRows)
private def box28797_6_gram2_run32 : Option (Grid 12) := box28797_6_gram2_run32Rows.map Grid.ofRows
private theorem box28797_6_gram2_run32_eq : (box28797_6_gram2_run0.bind (run row28797Orientation.signs 32 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a2919681658154819281)) = box28797_6_gram2_run32 := by decide +kernel

private def box28797_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram2_run32.bind (run row28797Orientation.signs 3 0xa865a6728672))).map Grid.toRows)
private def box28797_6_gram2_run64 : Option (Grid 12) := box28797_6_gram2_run64Rows.map Grid.ofRows
private theorem box28797_6_gram2_run64_eq : (box28797_6_gram2_run32.bind (run row28797Orientation.signs 3 0xa865a6728672)) = box28797_6_gram2_run64 := by decide +kernel

private theorem box28797_6_gram2_run : box28797_6_gram1_left.bind (run row28797Orientation.signs 67 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a29196816581548192814281874186219521532194709840714084308130a497a186a684a28452842184617491437192a0827082a6728672874276428142804287409240324071408420) = box28797_6_gram2_run64 :=
  run_from_eq row28797Orientation.signs 32 35 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a29196816581548192814281874186219521532194709840714084308130a497a186a684a28452842184617491437192a0827082a6728672874276428142804287409240324071408420 box28797_6_gram2_run0_eq (run_from_eq row28797Orientation.signs 32 3 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a2919681658154819281 box28797_6_gram2_run32_eq (box28797_6_gram2_run64_eq))

def box28797_6_gram2 : Tree 12 := .close 67 0xa865a672867265818561a261a6518741a670714065b9a28795b6a18696b5a68465842184a084608461748764954371827082a6728672874276426042a29196816581548192814281874186219521532194709840714084308130a497a186a684a28452842184617491437192a0827082a6728672874276428142804287409240324071408420
private theorem box28797_6_gram2_checked : box28797_6_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_6_gram2_run (by decide +kernel)

private def box28797_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram1_right.bind (run row28797Orientation.signs 32 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b861862194707340b8a9b1656584528461748493984391439043ba916581982194707140a186a6846174927371927182a672867287427642704287919281324071402140))).map Grid.toRows)
private def box28797_6_gram3_run0 : Option (Grid 12) := box28797_6_gram3_run0Rows.map Grid.ofRows
private theorem box28797_6_gram3_run0_eq : (box28797_6_gram1_right.bind (run row28797Orientation.signs 32 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b861862194707340b8a9b1656584528461748493984391439043ba916581982194707140a186a6846174927371927182a672867287427642704287919281324071402140)) = box28797_6_gram3_run0 := by decide +kernel

private def box28797_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram3_run0.bind (run row28797Orientation.signs 32 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b8618621))).map Grid.toRows)
private def box28797_6_gram3_run32 : Option (Grid 12) := box28797_6_gram3_run32Rows.map Grid.ofRows
private theorem box28797_6_gram3_run32_eq : (box28797_6_gram3_run0.bind (run row28797Orientation.signs 32 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b8618621)) = box28797_6_gram3_run32 := by decide +kernel

private def box28797_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram3_run32.bind (run row28797Orientation.signs 5 0x219552b395b2b39292b1))).map Grid.toRows)
private def box28797_6_gram3_run64 : Option (Grid 12) := box28797_6_gram3_run64Rows.map Grid.ofRows
private theorem box28797_6_gram3_run64_eq : (box28797_6_gram3_run32.bind (run row28797Orientation.signs 5 0x219552b395b2b39292b1)) = box28797_6_gram3_run64 := by decide +kernel

private theorem box28797_6_gram3_run : box28797_6_gram1_right.bind (run row28797Orientation.signs 69 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b861862194707340b8a9b1656584528461748493984391439043ba916581982194707140a186a6846174927371927182a672867287427642704287919281324071402140) = box28797_6_gram3_run64 :=
  run_from_eq row28797Orientation.signs 32 37 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b861862194707340b8a9b1656584528461748493984391439043ba916581982194707140a186a6846174927371927182a672867287427642704287919281324071402140 box28797_6_gram3_run0_eq (run_from_eq row28797Orientation.signs 32 5 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b8618621 box28797_6_gram3_run32_eq (box28797_6_gram3_run64_eq))

def box28797_6_gram3 : Tree 12 := .close 69 0x219552b395b2b39292b1b29192815281b2619521b321532152b9b1858143b192b891b2919281b861b26152619821952165b8b18584939273914381439281b861b18586728742b861862194707340b8a9b1656584528461748493984391439043ba916581982194707140a186a6846174927371927182a672867287427642704287919281324071402140
private theorem box28797_6_gram3_checked : box28797_6_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_6_gram3_run (by decide +kernel)

def box28797_6_gram1 : Tree 12 := .split 3 0x84935281a284 2 4 (-112193132586222) box28797_6_gram2 box28797_6_gram3
private theorem box28797_6_gram1_checked : box28797_6_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_6_gram1_run box28797_6_gram1_left_eq box28797_6_gram1_right_eq box28797_6_gram2_checked box28797_6_gram3_checked

private def box28797_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_6_gram0_right.bind (run row28797Orientation.signs 28 0x7043739270828742804287329281982187902190423081303210849380939083927391439043739294728032928142319821219092403240))).map Grid.toRows)
private def box28797_6_gram4_run0 : Option (Grid 12) := box28797_6_gram4_run0Rows.map Grid.ofRows
private theorem box28797_6_gram4_run0_eq : (box28797_6_gram0_right.bind (run row28797Orientation.signs 28 0x7043739270828742804287329281982187902190423081303210849380939083927391439043739294728032928142319821219092403240)) = box28797_6_gram4_run0 := by decide +kernel

private theorem box28797_6_gram4_run : box28797_6_gram0_right.bind (run row28797Orientation.signs 28 0x7043739270828742804287329281982187902190423081303210849380939083927391439043739294728032928142319821219092403240) = box28797_6_gram4_run0 :=
  box28797_6_gram4_run0_eq

def box28797_6_gram4 : Tree 12 := .close 28 0x7043739270828742804287329281982187902190423081303210849380939083927391439043739294728032928142319821219092403240
private theorem box28797_6_gram4_checked : box28797_6_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_6_gram4_run (by decide +kernel)

def box28797_6_gram0 : Tree 12 := .split 25 0x4231321021909273928132812190947052109273907391435043548192814281328154612190947092702170734092407130 2 4 (-94228559002220) box28797_6_gram1 box28797_6_gram4
private theorem box28797_6_gram0_checked : box28797_6_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_6_start = true :=
  Tree.checkToFrom_split_eq box28797_6_gram0_run box28797_6_gram0_left_eq box28797_6_gram0_right_eq box28797_6_gram1_checked box28797_6_gram4_checked

def box28797_6 : CoherenceTree 12 := .box box28797_6_gram0

theorem box28797_6_checked : box28797_6.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box28797_6_gram0)
    box28797_6_start_eq box28797_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

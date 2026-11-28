module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12.Bounds

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram2_left.bind (run row27773Orientation.signs 20 0x90536372403150214350325021509540a287b2649053764282714351425153215021325021505210))).map Grid.toRows)
private def box27773_12_gram3_run0 : Option (Grid 12) := box27773_12_gram3_run0Rows.map Grid.ofRows
private theorem box27773_12_gram3_run0_eq : (box27773_12_gram2_left.bind (run row27773Orientation.signs 20 0x90536372403150214350325021509540a287b2649053764282714351425153215021325021505210)) = box27773_12_gram3_run0 := by decide +kernel

private theorem box27773_12_gram3_run : box27773_12_gram2_left.bind (run row27773Orientation.signs 20 0x90536372403150214350325021509540a287b2649053764282714351425153215021325021505210) = box27773_12_gram3_run0 :=
  box27773_12_gram3_run0_eq

private def box27773_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram3_run0 0 0 0 5 (56559974196515) false).map Grid.toRows)
private def box27773_12_gram3_left : Option (Grid 12) := box27773_12_gram3_leftRows.map Grid.ofRows
private theorem box27773_12_gram3_left_eq : splitChild? row27773Orientation.signs box27773_12_gram3_run0 0 0 0 5 (56559974196515) false = box27773_12_gram3_left := by decide +kernel

private def box27773_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram3_run0 0 0 0 5 (56559974196515) true).map Grid.toRows)
private def box27773_12_gram3_right : Option (Grid 12) := box27773_12_gram3_rightRows.map Grid.ofRows
private theorem box27773_12_gram3_right_eq : splitChild? row27773Orientation.signs box27773_12_gram3_run0 0 0 0 5 (56559974196515) true = box27773_12_gram3_right := by decide +kernel

private def box27773_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065a065b593a0839653905360536372b3627652a3526352605275328032a281a25182317321532150213250215095405210))).map Grid.toRows)
private def box27773_12_gram4_run0 : Option (Grid 12) := box27773_12_gram4_run0Rows.map Grid.ofRows
private theorem box27773_12_gram4_run0_eq : (box27773_12_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065a065b593a0839653905360536372b3627652a3526352605275328032a281a25182317321532150213250215095405210)) = box27773_12_gram4_run0 := by decide +kernel

private theorem box27773_12_gram4_run : box27773_12_gram3_left.bind (run row27773Orientation.signs 27 0xb096b0a5b065a065b593a0839653905360536372b3627652a3526352605275328032a281a25182317321532150213250215095405210) = box27773_12_gram4_run0 :=
  box27773_12_gram4_run0_eq

def box27773_12_gram4 : Tree 12 := .close 27 0xb096b0a5b065a065b593a0839653905360536372b3627652a3526352605275328032a281a25182317321532150213250215095405210
private theorem box27773_12_gram4_checked : box27773_12_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram4_run (by decide +kernel)

private def box27773_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram3_right.bind (run row27773Orientation.signs 27 0xa671b490a7817154b362b0627632753261329540b495b2647354b59390536372b3626352615260527532405142314350325021509540))).map Grid.toRows)
private def box27773_12_gram5_run0 : Option (Grid 12) := box27773_12_gram5_run0Rows.map Grid.ofRows
private theorem box27773_12_gram5_run0_eq : (box27773_12_gram3_right.bind (run row27773Orientation.signs 27 0xa671b490a7817154b362b0627632753261329540b495b2647354b59390536372b3626352615260527532405142314350325021509540)) = box27773_12_gram5_run0 := by decide +kernel

private theorem box27773_12_gram5_run : box27773_12_gram3_right.bind (run row27773Orientation.signs 27 0xa671b490a7817154b362b0627632753261329540b495b2647354b59390536372b3626352615260527532405142314350325021509540) = box27773_12_gram5_run0 :=
  box27773_12_gram5_run0_eq

private def box27773_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram5_run0 0 0 1 2 (75651424463176) false).map Grid.toRows)
private def box27773_12_gram5_left : Option (Grid 12) := box27773_12_gram5_leftRows.map Grid.ofRows
private theorem box27773_12_gram5_left_eq : splitChild? row27773Orientation.signs box27773_12_gram5_run0 0 0 1 2 (75651424463176) false = box27773_12_gram5_left := by decide +kernel

private def box27773_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram5_run0 0 0 1 2 (75651424463176) true).map Grid.toRows)
private def box27773_12_gram5_right : Option (Grid 12) := box27773_12_gram5_rightRows.map Grid.ofRows
private theorem box27773_12_gram5_right_eq : splitChild? row27773Orientation.signs box27773_12_gram5_run0 0 0 1 2 (75651424463176) true = box27773_12_gram5_right := by decide +kernel

private def box27773_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram5_left.bind (run row27773Orientation.signs 32 0xb0a5a065b064b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b064715461547054b593905364726372b36263526152605275328032425140517321532150215210))).map Grid.toRows)
private def box27773_12_gram6_run0 : Option (Grid 12) := box27773_12_gram6_run0Rows.map Grid.ofRows
private theorem box27773_12_gram6_run0_eq : (box27773_12_gram5_left.bind (run row27773Orientation.signs 32 0xb0a5a065b064b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b064715461547054b593905364726372b36263526152605275328032425140517321532150215210)) = box27773_12_gram6_run0 := by decide +kernel

private def box27773_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram6_run0.bind (run row27773Orientation.signs 8 0xb0a5a065b064b593a08364726072a352))).map Grid.toRows)
private def box27773_12_gram6_run32 : Option (Grid 12) := box27773_12_gram6_run32Rows.map Grid.ofRows
private theorem box27773_12_gram6_run32_eq : (box27773_12_gram6_run0.bind (run row27773Orientation.signs 8 0xb0a5a065b064b593a08364726072a352)) = box27773_12_gram6_run32 := by decide +kernel

private theorem box27773_12_gram6_run : box27773_12_gram5_left.bind (run row27773Orientation.signs 40 0xb0a5a065b064b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b064715461547054b593905364726372b36263526152605275328032425140517321532150215210) = box27773_12_gram6_run32 :=
  run_from_eq row27773Orientation.signs 32 8 0xb0a5a065b064b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b064715461547054b593905364726372b36263526152605275328032425140517321532150215210 box27773_12_gram6_run0_eq (box27773_12_gram6_run32_eq)

def box27773_12_gram6 : Tree 12 := .close 40 0xb0a5a065b064b593a08364726072a352a2818271425153215021b490325021509540b365a265a165b064715461547054b593905364726372b36263526152605275328032425140517321532150215210
private theorem box27773_12_gram6_checked : box27773_12_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27773_12_gram6_run (by decide +kernel)

private def box27773_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram5_right.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490a2b6b2a5b065b5939053b362b0528032a671a271a2b6b2a5a065b5936072a781a671a2719540a2b6b36571547054b59391539053615276327532613273215321))).map Grid.toRows)
private def box27773_12_gram7_run0 : Option (Grid 12) := box27773_12_gram7_run0Rows.map Grid.ofRows
private theorem box27773_12_gram7_run0_eq : (box27773_12_gram5_right.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490a2b6b2a5b065b5939053b362b0528032a671a271a2b6b2a5a065b5936072a781a671a2719540a2b6b36571547054b59391539053615276327532613273215321)) = box27773_12_gram7_run0 := by decide +kernel

private def box27773_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram7_run0.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490))).map Grid.toRows)
private def box27773_12_gram7_run32 : Option (Grid 12) := box27773_12_gram7_run32Rows.map Grid.ofRows
private theorem box27773_12_gram7_run32_eq : (box27773_12_gram7_run0.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490)) = box27773_12_gram7_run32 := by decide +kernel

private def box27773_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram7_run32.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632))).map Grid.toRows)
private def box27773_12_gram7_run64 : Option (Grid 12) := box27773_12_gram7_run64Rows.map Grid.ofRows
private theorem box27773_12_gram7_run64_eq : (box27773_12_gram7_run32.bind (run row27773Orientation.signs 32 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632)) = box27773_12_gram7_run64 := by decide +kernel

private def box27773_12_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram7_run64.bind (run row27773Orientation.signs 4 0xba74b764a7547632))).map Grid.toRows)
private def box27773_12_gram7_run96 : Option (Grid 12) := box27773_12_gram7_run96Rows.map Grid.ofRows
private theorem box27773_12_gram7_run96_eq : (box27773_12_gram7_run64.bind (run row27773Orientation.signs 4 0xba74b764a7547632)) = box27773_12_gram7_run96 := by decide +kernel

private theorem box27773_12_gram7_run : box27773_12_gram5_right.bind (run row27773Orientation.signs 100 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490a2b6b2a5b065b5939053b362b0528032a671a271a2b6b2a5a065b5936072a781a671a2719540a2b6b36571547054b59391539053615276327532613273215321) = box27773_12_gram7_run96 :=
  run_from_eq row27773Orientation.signs 32 68 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490a2b6b2a5b065b5939053b362b0528032a671a271a2b6b2a5a065b5936072a781a671a2719540a2b6b36571547054b59391539053615276327532613273215321 box27773_12_gram7_run0_eq (run_from_eq row27773Orientation.signs 32 36 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490 box27773_12_gram7_run32_eq (run_from_eq row27773Orientation.signs 32 4 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632 box27773_12_gram7_run64_eq (box27773_12_gram7_run96_eq)))

def box27773_12_gram7 : Tree 12 := .close 100 0xba74b764a75476327532b7a1a781a721a4b0b490b190a4506350a0b9b0a9a2b652b67386b276b17686a560a5a165a065a6b4b764b0647154b193a0838672a3526352615260527632853275328271a9b0b490a950a450a640954085309130a0b952b6b064b593a083b362a3526352b052b490a950a45052b6b2a5b064b593a083b362a352b052b490a2b6b2a5b065b5939053b362b0528032a671a271a2b6b2a5a065b5936072a781a671a2719540a2b6b36571547054b59391539053615276327532613273215321
private theorem box27773_12_gram7_checked : box27773_12_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27773_12_gram7_run (by decide +kernel)

def box27773_12_gram5 : Tree 12 := .split 27 0xa671b490a7817154b362b0627632753261329540b495b2647354b59390536372b3626352615260527532405142314350325021509540 1 2 (75651424463176) box27773_12_gram6 box27773_12_gram7
private theorem box27773_12_gram5_checked : box27773_12_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27773_12_gram5_run box27773_12_gram5_left_eq box27773_12_gram5_right_eq box27773_12_gram6_checked box27773_12_gram7_checked

def box27773_12_gram3 : Tree 12 := .split 20 0x90536372403150214350325021509540a287b2649053764282714351425153215021325021505210 0 5 (56559974196515) box27773_12_gram4 box27773_12_gram5
theorem box27773_12_gram3_checked : box27773_12_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_12_gram3_run box27773_12_gram3_left_eq box27773_12_gram3_right_eq box27773_12_gram4_checked box27773_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

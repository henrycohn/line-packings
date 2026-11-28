module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box30398_0_start : Option (Grid 12) := box30398_0_startRows.map Grid.ofRows
private theorem box30398_0_start_eq : (some (angleStart row30398Pattern row30398Cuts (203787883138514, 204526754952379))) = box30398_0_start := by decide +kernel

private def box30398_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_start.bind (run row30398Orientation.signs 16 0x3210215331b575b34081b38781b5ba84b18474b975b8b897b6976497b8937263))).map Grid.toRows)
private def box30398_0_gram0_run0 : Option (Grid 12) := box30398_0_gram0_run0Rows.map Grid.ofRows
private theorem box30398_0_gram0_run0_eq : (box30398_0_start.bind (run row30398Orientation.signs 16 0x3210215331b575b34081b38781b5ba84b18474b975b8b897b6976497b8937263)) = box30398_0_gram0_run0 := by decide +kernel

private theorem box30398_0_gram0_run : box30398_0_start.bind (run row30398Orientation.signs 16 0x3210215331b575b34081b38781b5ba84b18474b975b8b897b6976497b8937263) = box30398_0_gram0_run0 :=
  box30398_0_gram0_run0_eq

private def box30398_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_0_gram0_run0 0 0 4 7 (-102208097043048) false).map Grid.toRows)
private def box30398_0_gram0_left : Option (Grid 12) := box30398_0_gram0_leftRows.map Grid.ofRows
private theorem box30398_0_gram0_left_eq : splitChild? row30398Orientation.signs box30398_0_gram0_run0 0 0 4 7 (-102208097043048) false = box30398_0_gram0_left := by decide +kernel

private def box30398_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_0_gram0_run0 0 0 4 7 (-102208097043048) true).map Grid.toRows)
private def box30398_0_gram0_right : Option (Grid 12) := box30398_0_gram0_rightRows.map Grid.ofRows
private theorem box30398_0_gram0_right_eq : splitChild? row30398Orientation.signs box30398_0_gram0_run0 0 0 4 7 (-102208097043048) true = box30398_0_gram0_right := by decide +kernel

private def box30398_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_gram0_left.bind (run row30398Orientation.signs 32 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b9439792b6b6a464b3b0636052b6327481b05132104397b18771b4508465b392b342b32153748150814081321042b581b531b571b4b6a4b15454b354b7649743977184))).map Grid.toRows)
private def box30398_0_gram1_run0 : Option (Grid 12) := box30398_0_gram1_run0Rows.map Grid.ofRows
private theorem box30398_0_gram1_run0_eq : (box30398_0_gram0_left.bind (run row30398Orientation.signs 32 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b9439792b6b6a464b3b0636052b6327481b05132104397b18771b4508465b392b342b32153748150814081321042b581b531b571b4b6a4b15454b354b7649743977184)) = box30398_0_gram1_run0 := by decide +kernel

private def box30398_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_gram1_run0.bind (run row30398Orientation.signs 32 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b94397))).map Grid.toRows)
private def box30398_0_gram1_run32 : Option (Grid 12) := box30398_0_gram1_run32Rows.map Grid.ofRows
private theorem box30398_0_gram1_run32_eq : (box30398_0_gram1_run0.bind (run row30398Orientation.signs 32 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b94397)) = box30398_0_gram1_run32 := by decide +kernel

private def box30398_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_gram1_run32.bind (run row30398Orientation.signs 6 0x321032b931a8a8b792b6ba85))).map Grid.toRows)
private def box30398_0_gram1_run64 : Option (Grid 12) := box30398_0_gram1_run64Rows.map Grid.ofRows
private theorem box30398_0_gram1_run64_eq : (box30398_0_gram1_run32.bind (run row30398Orientation.signs 6 0x321032b931a8a8b792b6ba85)) = box30398_0_gram1_run64 := by decide +kernel

private theorem box30398_0_gram1_run : box30398_0_gram0_left.bind (run row30398Orientation.signs 70 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b9439792b6b6a464b3b0636052b6327481b05132104397b18771b4508465b392b342b32153748150814081321042b581b531b571b4b6a4b15454b354b7649743977184) = box30398_0_gram1_run64 :=
  run_from_eq row30398Orientation.signs 32 38 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b9439792b6b6a464b3b0636052b6327481b05132104397b18771b4508465b392b342b32153748150814081321042b581b531b571b4b6a4b15454b354b7649743977184 box30398_0_gram1_run0_eq (run_from_eq row30398Orientation.signs 32 6 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b94397 box30398_0_gram1_run32_eq (box30398_0_gram1_run64_eq))

def box30398_0_gram1 : Tree 12 := .close 70 0x321032b931a8a8b792b6ba85b28521b4b6a4ba748254b15464b354b3748343b2ba62a562b6326532a2814281a54182402130321032b9829792b64296b6a464b392b3215332b072b932b9439792b6b6a464b3b0636052b6327481b05132104397b18771b4508465b392b342b32153748150814081321042b581b531b571b4b6a4b15454b354b7649743977184
private theorem box30398_0_gram1_checked : box30398_0_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30398_0_gram1_run (by decide +kernel)

private def box30398_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_gram0_right.bind (run row30398Orientation.signs 32 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153a281213072b932b9829792a6a281213032b9829792a6a2b32153321072b932b992a6a2b32153321032b992a6a2b3215332b992a6a2b3a397a9b7a8b74397ba74))).map Grid.toRows)
private def box30398_0_gram2_run0 : Option (Grid 12) := box30398_0_gram2_run0Rows.map Grid.ofRows
private theorem box30398_0_gram2_run0_eq : (box30398_0_gram0_right.bind (run row30398Orientation.signs 32 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153a281213072b932b9829792a6a281213032b9829792a6a2b32153321072b932b992a6a2b32153321032b992a6a2b3215332b992a6a2b3a397a9b7a8b74397ba74)) = box30398_0_gram2_run0 := by decide +kernel

private def box30398_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_0_gram2_run0.bind (run row30398Orientation.signs 30 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153))).map Grid.toRows)
private def box30398_0_gram2_run32 : Option (Grid 12) := box30398_0_gram2_run32Rows.map Grid.ofRows
private theorem box30398_0_gram2_run32_eq : (box30398_0_gram2_run0.bind (run row30398Orientation.signs 30 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153)) = box30398_0_gram2_run32 := by decide +kernel

private theorem box30398_0_gram2_run : box30398_0_gram0_right.bind (run row30398Orientation.signs 62 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153a281213072b932b9829792a6a281213032b9829792a6a2b32153321072b932b992a6a2b32153321032b992a6a2b3215332b992a6a2b3a397a9b7a8b74397ba74) = box30398_0_gram2_run32 :=
  run_from_eq row30398Orientation.signs 32 30 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153a281213072b932b9829792a6a281213032b9829792a6a2b32153321072b932b992a6a2b32153321032b992a6a2b3215332b992a6a2b3a397a9b7a8b74397ba74 box30398_0_gram2_run0_eq (box30398_0_gram2_run32_eq)

def box30398_0_gram2 : Tree 12 := .close 62 0x432121303120321032b921a88297429792a6a296429631b5729492b374b243b2b132a28142818251423021303120321072b932b9829792a642962153a281213072b932b9829792a6a281213032b9829792a6a2b32153321072b932b992a6a2b32153321032b992a6a2b3215332b992a6a2b3a397a9b7a8b74397ba74
private theorem box30398_0_gram2_checked : box30398_0_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box30398_0_gram2_run (by decide +kernel)

def box30398_0_gram0 : Tree 12 := .split 16 0x3210215331b575b34081b38781b5ba84b18474b975b8b897b6976497b8937263 4 7 (-102208097043048) box30398_0_gram1 box30398_0_gram2
private theorem box30398_0_gram0_checked : box30398_0_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_0_start = true :=
  Tree.checkToFrom_split_eq box30398_0_gram0_run box30398_0_gram0_left_eq box30398_0_gram0_right_eq box30398_0_gram1_checked box30398_0_gram2_checked

def box30398_0 : CoherenceTree 12 := .box box30398_0_gram0

theorem box30398_0_checked : box30398_0.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box30398_0_gram0)
    box30398_0_start_eq box30398_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

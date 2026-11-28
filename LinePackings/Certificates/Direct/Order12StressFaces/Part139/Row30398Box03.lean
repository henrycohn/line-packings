module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30398_3_start : Option (Grid 12) := box30398_3_startRows.map Grid.ofRows
private theorem box30398_3_start_eq : (some (angleStart row30398Pattern row30398Cuts (206004498580110, 206373934487043))) = box30398_3_start := by decide +kernel

private def box30398_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_start.bind (run row30398Orientation.signs 28 0x81b592b3b632748140813210a98771b531b572b32153b1a8a8b781b531b575b3ba81b1a8a8b7b38781b5ba84b18475b8b897b697a184b893))).map Grid.toRows)
private def box30398_3_gram0_run0 : Option (Grid 12) := box30398_3_gram0_run0Rows.map Grid.ofRows
private theorem box30398_3_gram0_run0_eq : (box30398_3_start.bind (run row30398Orientation.signs 28 0x81b592b3b632748140813210a98771b531b572b32153b1a8a8b781b531b575b3ba81b1a8a8b7b38781b5ba84b18475b8b897b697a184b893)) = box30398_3_gram0_run0 := by decide +kernel

private theorem box30398_3_gram0_run : box30398_3_start.bind (run row30398Orientation.signs 28 0x81b592b3b632748140813210a98771b531b572b32153b1a8a8b781b531b575b3ba81b1a8a8b7b38781b5ba84b18475b8b897b697a184b893) = box30398_3_gram0_run0 :=
  box30398_3_gram0_run0_eq

private def box30398_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_3_gram0_run0 0 0 4 7 (-94693913293587) false).map Grid.toRows)
private def box30398_3_gram0_left : Option (Grid 12) := box30398_3_gram0_leftRows.map Grid.ofRows
private theorem box30398_3_gram0_left_eq : splitChild? row30398Orientation.signs box30398_3_gram0_run0 0 0 4 7 (-94693913293587) false = box30398_3_gram0_left := by decide +kernel

private def box30398_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_3_gram0_run0 0 0 4 7 (-94693913293587) true).map Grid.toRows)
private def box30398_3_gram0_right : Option (Grid 12) := box30398_3_gram0_rightRows.map Grid.ofRows
private theorem box30398_3_gram0_right_eq : splitChild? row30398Orientation.signs box30398_3_gram0_run0 0 0 4 7 (-94693913293587) true = box30398_3_gram0_right := by decide +kernel

private def box30398_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_gram0_left.bind (run row30398Orientation.signs 32 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b260527481b08150414397b097b187429671b465b354b390b37481b081b051b0415041439792b642b571b4b6a454b3ba817481708154b764974397b18771b47184))).map Grid.toRows)
private def box30398_3_gram1_run0 : Option (Grid 12) := box30398_3_gram1_run0Rows.map Grid.ofRows
private theorem box30398_3_gram1_run0_eq : (box30398_3_gram0_left.bind (run row30398Orientation.signs 32 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b260527481b08150414397b097b187429671b465b354b390b37481b081b051b0415041439792b642b571b4b6a454b3ba817481708154b764974397b18771b47184)) = box30398_3_gram1_run0 := by decide +kernel

private def box30398_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_gram1_run0.bind (run row30398Orientation.signs 32 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b2))).map Grid.toRows)
private def box30398_3_gram1_run32 : Option (Grid 12) := box30398_3_gram1_run32Rows.map Grid.ofRows
private theorem box30398_3_gram1_run32_eq : (box30398_3_gram1_run0.bind (run row30398Orientation.signs 32 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b2)) = box30398_3_gram1_run32 := by decide +kernel

private def box30398_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_gram1_run32.bind (run row30398Orientation.signs 20 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632))).map Grid.toRows)
private def box30398_3_gram1_run64 : Option (Grid 12) := box30398_3_gram1_run64Rows.map Grid.ofRows
private theorem box30398_3_gram1_run64_eq : (box30398_3_gram1_run32.bind (run row30398Orientation.signs 20 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632)) = box30398_3_gram1_run64 := by decide +kernel

private theorem box30398_3_gram1_run : box30398_3_gram0_left.bind (run row30398Orientation.signs 84 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b260527481b08150414397b097b187429671b465b354b390b37481b081b051b0415041439792b642b571b4b6a454b3ba817481708154b764974397b18771b47184) = box30398_3_gram1_run64 :=
  run_from_eq row30398Orientation.signs 32 52 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b260527481b08150414397b097b187429671b465b354b390b37481b081b051b0415041439792b642b571b4b6a454b3ba817481708154b764974397b18771b47184 box30398_3_gram1_run0_eq (run_from_eq row30398Orientation.signs 32 20 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b2 box30398_3_gram1_run32_eq (box30398_3_gram1_run64_eq))

def box30398_3_gram1 : Tree 12 := .close 84 0x21b5218482548493b263824343b22130321063b932b992b6429621b4b6a464b392b342b343b2b632321063b932b94397429621b492b342b3b632748132b0b18792b6429671b4b6a464b392b3b06343b26052b6327481b081504132b04397b18771b454b3b06343b260527481b08150414397b097b187429671b465b354b390b37481b081b051b0415041439792b642b571b4b6a454b3ba817481708154b764974397b18771b47184
private theorem box30398_3_gram1_checked : box30398_3_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30398_3_gram1_run (by decide +kernel)

private def box30398_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_gram0_right.bind (run row30398Orientation.signs 32 0xa296a2859285a5b395b38273a53282a12130321032b921a8a9b7a5b7a3b78297b38792a6a296b9a4a2b392b372b9a9b7b897a397a98792a6b9a4a2b3a398a9b7a8b7ba74))).map Grid.toRows)
private def box30398_3_gram2_run0 : Option (Grid 12) := box30398_3_gram2_run0Rows.map Grid.ofRows
private theorem box30398_3_gram2_run0_eq : (box30398_3_gram0_right.bind (run row30398Orientation.signs 32 0xa296a2859285a5b395b38273a53282a12130321032b921a8a9b7a5b7a3b78297b38792a6a296b9a4a2b392b372b9a9b7b897a397a98792a6b9a4a2b3a398a9b7a8b7ba74)) = box30398_3_gram2_run0 := by decide +kernel

private def box30398_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_3_gram2_run0.bind (run row30398Orientation.signs 2 0xa296a285))).map Grid.toRows)
private def box30398_3_gram2_run32 : Option (Grid 12) := box30398_3_gram2_run32Rows.map Grid.ofRows
private theorem box30398_3_gram2_run32_eq : (box30398_3_gram2_run0.bind (run row30398Orientation.signs 2 0xa296a285)) = box30398_3_gram2_run32 := by decide +kernel

private theorem box30398_3_gram2_run : box30398_3_gram0_right.bind (run row30398Orientation.signs 34 0xa296a2859285a5b395b38273a53282a12130321032b921a8a9b7a5b7a3b78297b38792a6a296b9a4a2b392b372b9a9b7b897a397a98792a6b9a4a2b3a398a9b7a8b7ba74) = box30398_3_gram2_run32 :=
  run_from_eq row30398Orientation.signs 32 2 0xa296a2859285a5b395b38273a53282a12130321032b921a8a9b7a5b7a3b78297b38792a6a296b9a4a2b392b372b9a9b7b897a397a98792a6b9a4a2b3a398a9b7a8b7ba74 box30398_3_gram2_run0_eq (box30398_3_gram2_run32_eq)

def box30398_3_gram2 : Tree 12 := .close 34 0xa296a2859285a5b395b38273a53282a12130321032b921a8a9b7a5b7a3b78297b38792a6a296b9a4a2b392b372b9a9b7b897a397a98792a6b9a4a2b3a398a9b7a8b7ba74
private theorem box30398_3_gram2_checked : box30398_3_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box30398_3_gram2_run (by decide +kernel)

def box30398_3_gram0 : Tree 12 := .split 28 0x81b592b3b632748140813210a98771b531b572b32153b1a8a8b781b531b575b3ba81b1a8a8b7b38781b5ba84b18475b8b897b697a184b893 4 7 (-94693913293587) box30398_3_gram1 box30398_3_gram2
private theorem box30398_3_gram0_checked : box30398_3_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_3_start = true :=
  Tree.checkToFrom_split_eq box30398_3_gram0_run box30398_3_gram0_left_eq box30398_3_gram0_right_eq box30398_3_gram1_checked box30398_3_gram2_checked

def box30398_3 : CoherenceTree 12 := .box box30398_3_gram0

theorem box30398_3_checked : box30398_3.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30398_3_gram0)
    box30398_3_start_eq box30398_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

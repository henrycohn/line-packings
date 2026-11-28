module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box27958_3_start : Option (Grid 12) := box27958_3_startRows.map Grid.ofRows
private theorem box27958_3_start_eq : (some (angleStart row27958Pattern row27958Cuts (206743370393976, 207482242207841))) = box27958_3_start := by decide +kernel

private def box27958_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_start.bind (run row27958Orientation.signs 5 0x32102150738185718541))).map Grid.toRows)
private def box27958_3_gram0_run0 : Option (Grid 12) := box27958_3_gram0_run0Rows.map Grid.ofRows
private theorem box27958_3_gram0_run0_eq : (box27958_3_start.bind (run row27958Orientation.signs 5 0x32102150738185718541)) = box27958_3_gram0_run0 := by decide +kernel

private theorem box27958_3_gram0_run : box27958_3_start.bind (run row27958Orientation.signs 5 0x32102150738185718541) = box27958_3_gram0_run0 :=
  box27958_3_gram0_run0_eq

private def box27958_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_3_gram0_run0 0 0 3 7 (105560494628360) false).map Grid.toRows)
private def box27958_3_gram0_left : Option (Grid 12) := box27958_3_gram0_leftRows.map Grid.ofRows
private theorem box27958_3_gram0_left_eq : splitChild? row27958Orientation.signs box27958_3_gram0_run0 0 0 3 7 (105560494628360) false = box27958_3_gram0_left := by decide +kernel

private def box27958_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_3_gram0_run0 0 0 3 7 (105560494628360) true).map Grid.toRows)
private def box27958_3_gram0_right : Option (Grid 12) := box27958_3_gram0_rightRows.map Grid.ofRows
private theorem box27958_3_gram0_right_eq : splitChild? row27958Orientation.signs box27958_3_gram0_run0 0 0 3 7 (105560494628360) true = box27958_3_gram0_right := by decide +kernel

private theorem box27958_3_gram1_run : box27958_3_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_3_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_3_gram0_left

private def box27958_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_3_gram0_left 0 0 3 7 (66057367113141) false).map Grid.toRows)
private def box27958_3_gram1_left : Option (Grid 12) := box27958_3_gram1_leftRows.map Grid.ofRows
private theorem box27958_3_gram1_left_eq : splitChild? row27958Orientation.signs box27958_3_gram0_left 0 0 3 7 (66057367113141) false = box27958_3_gram1_left := by decide +kernel

private def box27958_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_3_gram0_left 0 0 3 7 (66057367113141) true).map Grid.toRows)
private def box27958_3_gram1_right : Option (Grid 12) := box27958_3_gram1_rightRows.map Grid.ofRows
private theorem box27958_3_gram1_right_eq : splitChild? row27958Orientation.signs box27958_3_gram0_left 0 0 3 7 (66057367113141) true = box27958_3_gram1_right := by decide +kernel

private def box27958_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371))).map Grid.toRows)
private def box27958_3_gram2_run0 : Option (Grid 12) := box27958_3_gram2_run0Rows.map Grid.ofRows
private theorem box27958_3_gram2_run0_eq : (box27958_3_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371)) = box27958_3_gram2_run0 := by decide +kernel

private theorem box27958_3_gram2_run : box27958_3_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371) = box27958_3_gram2_run0 :=
  box27958_3_gram2_run0_eq

def box27958_3_gram2 : Tree 12 := .close 3 0xb783b7535371
private theorem box27958_3_gram2_checked : box27958_3_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_3_gram2_run (by decide +kernel)

private def box27958_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_gram1_right.bind (run row27958Orientation.signs 32 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a3528471527121303210819342312130321032a5a3959175a2535341213095b832a5a39595739173914385714371327095b894b843759783b9738173b75353717031))).map Grid.toRows)
private def box27958_3_gram3_run0 : Option (Grid 12) := box27958_3_gram3_run0Rows.map Grid.ofRows
private theorem box27958_3_gram3_run0_eq : (box27958_3_gram1_right.bind (run row27958Orientation.signs 32 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a3528471527121303210819342312130321032a5a3959175a2535341213095b832a5a39595739173914385714371327095b894b843759783b9738173b75353717031)) = box27958_3_gram3_run0 := by decide +kernel

private def box27958_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_gram3_run0.bind (run row27958Orientation.signs 17 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a352))).map Grid.toRows)
private def box27958_3_gram3_run32 : Option (Grid 12) := box27958_3_gram3_run32Rows.map Grid.ofRows
private theorem box27958_3_gram3_run32_eq : (box27958_3_gram3_run0.bind (run row27958Orientation.signs 17 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a352)) = box27958_3_gram3_run32 := by decide +kernel

private theorem box27958_3_gram3_run : box27958_3_gram1_right.bind (run row27958Orientation.signs 49 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a3528471527121303210819342312130321032a5a3959175a2535341213095b832a5a39595739173914385714371327095b894b843759783b9738173b75353717031) = box27958_3_gram3_run32 :=
  run_from_eq row27958Orientation.signs 32 17 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a3528471527121303210819342312130321032a5a3959175a2535341213095b832a5a39595739173914385714371327095b894b843759783b9738173b75353717031 box27958_3_gram3_run0_eq (box27958_3_gram3_run32_eq)

def box27958_3_gram3 : Tree 12 := .close 49 0x42a8a2b6a893ba53b253a35282715271427121303210a2b632a5ba53b253a253a3528471527121303210819342312130321032a5a3959175a2535341213095b832a5a39595739173914385714371327095b894b843759783b9738173b75353717031
private theorem box27958_3_gram3_checked : box27958_3_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_3_gram3_run (by decide +kernel)

def box27958_3_gram1 : Tree 12 := .split 0 0x0 3 7 (66057367113141) box27958_3_gram2 box27958_3_gram3
private theorem box27958_3_gram1_checked : box27958_3_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_3_gram1_run box27958_3_gram1_left_eq box27958_3_gram1_right_eq box27958_3_gram2_checked box27958_3_gram3_checked

private def box27958_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_gram0_right.bind (run row27958Orientation.signs 32 0xa5325321321052a9a2b692a5a395a295928395738273ba53b2539572a35252717321532121303210a398a89397839283a3528271527173215321213032102130321021733271))).map Grid.toRows)
private def box27958_3_gram4_run0 : Option (Grid 12) := box27958_3_gram4_run0Rows.map Grid.ofRows
private theorem box27958_3_gram4_run0_eq : (box27958_3_gram0_right.bind (run row27958Orientation.signs 32 0xa5325321321052a9a2b692a5a395a295928395738273ba53b2539572a35252717321532121303210a398a89397839283a3528271527173215321213032102130321021733271)) = box27958_3_gram4_run0 := by decide +kernel

private def box27958_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_3_gram4_run0.bind (run row27958Orientation.signs 3 0xa53253213210))).map Grid.toRows)
private def box27958_3_gram4_run32 : Option (Grid 12) := box27958_3_gram4_run32Rows.map Grid.ofRows
private theorem box27958_3_gram4_run32_eq : (box27958_3_gram4_run0.bind (run row27958Orientation.signs 3 0xa53253213210)) = box27958_3_gram4_run32 := by decide +kernel

private theorem box27958_3_gram4_run : box27958_3_gram0_right.bind (run row27958Orientation.signs 35 0xa5325321321052a9a2b692a5a395a295928395738273ba53b2539572a35252717321532121303210a398a89397839283a3528271527173215321213032102130321021733271) = box27958_3_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 3 0xa5325321321052a9a2b692a5a395a295928395738273ba53b2539572a35252717321532121303210a398a89397839283a3528271527173215321213032102130321021733271 box27958_3_gram4_run0_eq (box27958_3_gram4_run32_eq)

def box27958_3_gram4 : Tree 12 := .close 35 0xa5325321321052a9a2b692a5a395a295928395738273ba53b2539572a35252717321532121303210a398a89397839283a3528271527173215321213032102130321021733271
private theorem box27958_3_gram4_checked : box27958_3_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_3_gram4_run (by decide +kernel)

def box27958_3_gram0 : Tree 12 := .split 5 0x32102150738185718541 3 7 (105560494628360) box27958_3_gram1 box27958_3_gram4
private theorem box27958_3_gram0_checked : box27958_3_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_3_start = true :=
  Tree.checkToFrom_split_eq box27958_3_gram0_run box27958_3_gram0_left_eq box27958_3_gram0_right_eq box27958_3_gram1_checked box27958_3_gram4_checked

def box27958_3 : CoherenceTree 12 := .box box27958_3_gram0

theorem box27958_3_checked : box27958_3.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box27958_3_gram0)
    box27958_3_start_eq box27958_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27956_4_start : Option (Grid 12) := box27956_4_startRows.map Grid.ofRows
private theorem box27956_4_start_eq : (some (angleStart row27956Pattern row27956Cuts (207112806300908, 207482242207841))) = box27956_4_start := by decide +kernel

private def box27956_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_start.bind (run row27956Orientation.signs 11 0x4350321050212150a39598b173818571847185415021))).map Grid.toRows)
private def box27956_4_gram0_run0 : Option (Grid 12) := box27956_4_gram0_run0Rows.map Grid.ofRows
private theorem box27956_4_gram0_run0_eq : (box27956_4_start.bind (run row27956Orientation.signs 11 0x4350321050212150a39598b173818571847185415021)) = box27956_4_gram0_run0 := by decide +kernel

private theorem box27956_4_gram0_run : box27956_4_start.bind (run row27956Orientation.signs 11 0x4350321050212150a39598b173818571847185415021) = box27956_4_gram0_run0 :=
  box27956_4_gram0_run0_eq

private def box27956_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_4_gram0_run0 0 0 3 7 (102458838509191) false).map Grid.toRows)
private def box27956_4_gram0_left : Option (Grid 12) := box27956_4_gram0_leftRows.map Grid.ofRows
private theorem box27956_4_gram0_left_eq : splitChild? row27956Orientation.signs box27956_4_gram0_run0 0 0 3 7 (102458838509191) false = box27956_4_gram0_left := by decide +kernel

private def box27956_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_4_gram0_run0 0 0 3 7 (102458838509191) true).map Grid.toRows)
private def box27956_4_gram0_right : Option (Grid 12) := box27956_4_gram0_rightRows.map Grid.ofRows
private theorem box27956_4_gram0_right_eq : splitChild? row27956Orientation.signs box27956_4_gram0_run0 0 0 3 7 (102458838509191) true = box27956_4_gram0_right := by decide +kernel

private theorem box27956_4_gram1_run : box27956_4_gram0_left.bind (run row27956Orientation.signs 0 0x0) = box27956_4_gram0_left :=
  run_from_zero row27956Orientation.signs 0 box27956_4_gram0_left

private def box27956_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_4_gram0_left 0 0 3 7 (62888122685552) false).map Grid.toRows)
private def box27956_4_gram1_left : Option (Grid 12) := box27956_4_gram1_leftRows.map Grid.ofRows
private theorem box27956_4_gram1_left_eq : splitChild? row27956Orientation.signs box27956_4_gram0_left 0 0 3 7 (62888122685552) false = box27956_4_gram1_left := by decide +kernel

private def box27956_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_4_gram0_left 0 0 3 7 (62888122685552) true).map Grid.toRows)
private def box27956_4_gram1_right : Option (Grid 12) := box27956_4_gram1_rightRows.map Grid.ofRows
private theorem box27956_4_gram1_right_eq : splitChild? row27956Orientation.signs box27956_4_gram0_left 0 0 3 7 (62888122685552) true = box27956_4_gram1_right := by decide +kernel

private def box27956_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_gram1_left.bind (run row27956Orientation.signs 14 0x732032a5a3955273a253537170313270732032a5a395a25353717031))).map Grid.toRows)
private def box27956_4_gram2_run0 : Option (Grid 12) := box27956_4_gram2_run0Rows.map Grid.ofRows
private theorem box27956_4_gram2_run0_eq : (box27956_4_gram1_left.bind (run row27956Orientation.signs 14 0x732032a5a3955273a253537170313270732032a5a395a25353717031)) = box27956_4_gram2_run0 := by decide +kernel

private theorem box27956_4_gram2_run : box27956_4_gram1_left.bind (run row27956Orientation.signs 14 0x732032a5a3955273a253537170313270732032a5a395a25353717031) = box27956_4_gram2_run0 :=
  box27956_4_gram2_run0_eq

def box27956_4_gram2 : Tree 12 := .close 14 0x732032a5a3955273a253537170313270732032a5a395a25353717031
private theorem box27956_4_gram2_checked : box27956_4_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_4_gram2_run (by decide +kernel)

private def box27956_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_gram1_right.bind (run row27956Orientation.signs 32 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852a352a74282715271427132712130321092a532a5a395a2539253a352527153412130321092a532a5a2534371527142513270213032a5a3954375a25353717031))).map Grid.toRows)
private def box27956_4_gram3_run0 : Option (Grid 12) := box27956_4_gram3_run0Rows.map Grid.ofRows
private theorem box27956_4_gram3_run0_eq : (box27956_4_gram1_right.bind (run row27956Orientation.signs 32 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852a352a74282715271427132712130321092a532a5a395a2539253a352527153412130321092a532a5a2534371527142513270213032a5a3954375a25353717031)) = box27956_4_gram3_run0 := by decide +kernel

private def box27956_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_gram3_run0.bind (run row27956Orientation.signs 27 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852))).map Grid.toRows)
private def box27956_4_gram3_run32 : Option (Grid 12) := box27956_4_gram3_run32Rows.map Grid.ofRows
private theorem box27956_4_gram3_run32_eq : (box27956_4_gram3_run0.bind (run row27956Orientation.signs 27 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852)) = box27956_4_gram3_run32 := by decide +kernel

private theorem box27956_4_gram3_run : box27956_4_gram1_right.bind (run row27956Orientation.signs 59 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852a352a74282715271427132712130321092a532a5a395a2539253a352527153412130321092a532a5a2534371527142513270213032a5a3954375a25353717031) = box27956_4_gram3_run32 :=
  run_from_eq row27956Orientation.signs 32 27 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852a352a74282715271427132712130321092a532a5a395a2539253a352527153412130321092a532a5a2534371527142513270213032a5a3954375a25353717031 box27956_4_gram3_run0_eq (box27956_4_gram3_run32_eq)

def box27956_4_gram3 : Tree 12 := .close 59 0x42a8a893a352a8428271527142713271213032a5a395a574a753a253a7425271427132712130321032a5a395a574a893a753a2539852a352a74282715271427132712130321092a532a5a395a2539253a352527153412130321092a532a5a2534371527142513270213032a5a3954375a25353717031
private theorem box27956_4_gram3_checked : box27956_4_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27956_4_gram3_run (by decide +kernel)

def box27956_4_gram1 : Tree 12 := .split 0 0x0 3 7 (62888122685552) box27956_4_gram2 box27956_4_gram3
private theorem box27956_4_gram1_checked : box27956_4_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_4_gram1_run box27956_4_gram1_left_eq box27956_4_gram1_right_eq box27956_4_gram2_checked box27956_4_gram3_checked

private def box27956_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_gram0_right.bind (run row27956Orientation.signs 32 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062a852a352a152615281328271527140515321502121303210a8b9a395a29598b39283827152712130531032109875b38497832173975392535043b35243713271))).map Grid.toRows)
private def box27956_4_gram4_run0 : Option (Grid 12) := box27956_4_gram4_run0Rows.map Grid.ofRows
private theorem box27956_4_gram4_run0_eq : (box27956_4_gram0_right.bind (run row27956Orientation.signs 32 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062a852a352a152615281328271527140515321502121303210a8b9a395a29598b39283827152712130531032109875b38497832173975392535043b35243713271)) = box27956_4_gram4_run0 := by decide +kernel

private def box27956_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_4_gram4_run0.bind (run row27956Orientation.signs 21 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062))).map Grid.toRows)
private def box27956_4_gram4_run32 : Option (Grid 12) := box27956_4_gram4_run32Rows.map Grid.ofRows
private theorem box27956_4_gram4_run32_eq : (box27956_4_gram4_run0.bind (run row27956Orientation.signs 21 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062)) = box27956_4_gram4_run32 := by decide +kernel

private theorem box27956_4_gram4_run : box27956_4_gram0_right.bind (run row27956Orientation.signs 53 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062a852a352a152615281328271527140515321502121303210a8b9a395a29598b39283827152712130531032109875b38497832173975392535043b35243713271) = box27956_4_gram4_run32 :=
  run_from_eq row27956Orientation.signs 32 21 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062a852a352a152615281328271527140515321502121303210a8b9a395a29598b39283827152712130531032109875b38497832173975392535043b35243713271 box27956_4_gram4_run0_eq (box27956_4_gram4_run32_eq)

def box27956_4_gram4 : Tree 12 := .close 53 0x1083817280628132803260328271632121306320321061a860a8328782a6a184a084a893a0538043a062a852a352a152615281328271527140515321502121303210a8b9a395a29598b39283827152712130531032109875b38497832173975392535043b35243713271
private theorem box27956_4_gram4_checked : box27956_4_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_4_gram4_run (by decide +kernel)

def box27956_4_gram0 : Tree 12 := .split 11 0x4350321050212150a39598b173818571847185415021 3 7 (102458838509191) box27956_4_gram1 box27956_4_gram4
private theorem box27956_4_gram0_checked : box27956_4_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_4_start = true :=
  Tree.checkToFrom_split_eq box27956_4_gram0_run box27956_4_gram0_left_eq box27956_4_gram0_right_eq box27956_4_gram1_checked box27956_4_gram4_checked

def box27956_4 : CoherenceTree 12 := .box box27956_4_gram0

theorem box27956_4_checked : box27956_4.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27956_4_gram0)
    box27956_4_start_eq box27956_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27958_7_start : Option (Grid 12) := box27958_7_startRows.map Grid.ofRows
private theorem box27958_7_start_eq : (some (angleStart row27958Pattern row27958Cuts (208590549928640, 208959985835573))) = box27958_7_start := by decide +kernel

private def box27958_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_start.bind (run row27958Orientation.signs 5 0x32102150857173518541))).map Grid.toRows)
private def box27958_7_gram0_run0 : Option (Grid 12) := box27958_7_gram0_run0Rows.map Grid.ofRows
private theorem box27958_7_gram0_run0_eq : (box27958_7_start.bind (run row27958Orientation.signs 5 0x32102150857173518541)) = box27958_7_gram0_run0 := by decide +kernel

private theorem box27958_7_gram0_run : box27958_7_start.bind (run row27958Orientation.signs 5 0x32102150857173518541) = box27958_7_gram0_run0 :=
  box27958_7_gram0_run0_eq

private def box27958_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram0_run0 0 0 3 7 (104846772805973) false).map Grid.toRows)
private def box27958_7_gram0_left : Option (Grid 12) := box27958_7_gram0_leftRows.map Grid.ofRows
private theorem box27958_7_gram0_left_eq : splitChild? row27958Orientation.signs box27958_7_gram0_run0 0 0 3 7 (104846772805973) false = box27958_7_gram0_left := by decide +kernel

private def box27958_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram0_run0 0 0 3 7 (104846772805973) true).map Grid.toRows)
private def box27958_7_gram0_right : Option (Grid 12) := box27958_7_gram0_rightRows.map Grid.ofRows
private theorem box27958_7_gram0_right_eq : splitChild? row27958Orientation.signs box27958_7_gram0_run0 0 0 3 7 (104846772805973) true = box27958_7_gram0_right := by decide +kernel

private theorem box27958_7_gram1_run : box27958_7_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_7_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_7_gram0_left

private def box27958_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram0_left 0 0 3 7 (68265267474020) false).map Grid.toRows)
private def box27958_7_gram1_left : Option (Grid 12) := box27958_7_gram1_leftRows.map Grid.ofRows
private theorem box27958_7_gram1_left_eq : splitChild? row27958Orientation.signs box27958_7_gram0_left 0 0 3 7 (68265267474020) false = box27958_7_gram1_left := by decide +kernel

private def box27958_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram0_left 0 0 3 7 (68265267474020) true).map Grid.toRows)
private def box27958_7_gram1_right : Option (Grid 12) := box27958_7_gram1_rightRows.map Grid.ofRows
private theorem box27958_7_gram1_right_eq : splitChild? row27958Orientation.signs box27958_7_gram0_left 0 0 3 7 (68265267474020) true = box27958_7_gram1_right := by decide +kernel

private def box27958_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27958_7_gram2_run0 : Option (Grid 12) := box27958_7_gram2_run0Rows.map Grid.ofRows
private theorem box27958_7_gram2_run0_eq : (box27958_7_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371)) = box27958_7_gram2_run0 := by decide +kernel

private theorem box27958_7_gram2_run : box27958_7_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371) = box27958_7_gram2_run0 :=
  box27958_7_gram2_run0_eq

def box27958_7_gram2 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27958_7_gram2_checked : box27958_7_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_7_gram2_run (by decide +kernel)

private def box27958_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram1_right.bind (run row27958Orientation.signs 32 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b852878571827121308193a253a39591759571321095b885718193917595715341213095b89573917391438571437195b894b843759783b9738173b75353713271))).map Grid.toRows)
private def box27958_7_gram3_run0 : Option (Grid 12) := box27958_7_gram3_run0Rows.map Grid.ofRows
private theorem box27958_7_gram3_run0_eq : (box27958_7_gram1_right.bind (run row27958Orientation.signs 32 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b852878571827121308193a253a39591759571321095b885718193917595715341213095b89573917391438571437195b894b843759783b9738173b75353713271)) = box27958_7_gram3_run0 := by decide +kernel

private def box27958_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram3_run0.bind (run row27958Orientation.signs 21 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b8))).map Grid.toRows)
private def box27958_7_gram3_run32 : Option (Grid 12) := box27958_7_gram3_run32Rows.map Grid.ofRows
private theorem box27958_7_gram3_run32_eq : (box27958_7_gram3_run0.bind (run row27958Orientation.signs 21 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b8)) = box27958_7_gram3_run32 := by decide +kernel

private theorem box27958_7_gram3_run : box27958_7_gram1_right.bind (run row27958Orientation.signs 53 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b852878571827121308193a253a39591759571321095b885718193917595715341213095b89573917391438571437195b894b843759783b9738173b75353713271) = box27958_7_gram3_run32 :=
  run_from_eq row27958Orientation.signs 32 21 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b852878571827121308193a253a39591759571321095b885718193917595715341213095b89573917391438571437195b894b843759783b9738173b75353713271 box27958_7_gram3_run0_eq (box27958_7_gram3_run32_eq)

private def box27958_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram3_run32 0 0 3 7 (86556020139996) false).map Grid.toRows)
private def box27958_7_gram3_left : Option (Grid 12) := box27958_7_gram3_leftRows.map Grid.ofRows
private theorem box27958_7_gram3_left_eq : splitChild? row27958Orientation.signs box27958_7_gram3_run32 0 0 3 7 (86556020139996) false = box27958_7_gram3_left := by decide +kernel

private def box27958_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_7_gram3_run32 0 0 3 7 (86556020139996) true).map Grid.toRows)
private def box27958_7_gram3_right : Option (Grid 12) := box27958_7_gram3_rightRows.map Grid.ofRows
private theorem box27958_7_gram3_right_eq : splitChild? row27958Orientation.signs box27958_7_gram3_run32 0 0 3 7 (86556020139996) true = box27958_7_gram3_right := by decide +kernel

private def box27958_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram3_left.bind (run row27958Orientation.signs 17 0xa532537152713270213073b8a2b6ba53b753b253a352537152713271703121303210))).map Grid.toRows)
private def box27958_7_gram4_run0 : Option (Grid 12) := box27958_7_gram4_run0Rows.map Grid.ofRows
private theorem box27958_7_gram4_run0_eq : (box27958_7_gram3_left.bind (run row27958Orientation.signs 17 0xa532537152713270213073b8a2b6ba53b753b253a352537152713271703121303210)) = box27958_7_gram4_run0 := by decide +kernel

private theorem box27958_7_gram4_run : box27958_7_gram3_left.bind (run row27958Orientation.signs 17 0xa532537152713270213073b8a2b6ba53b753b253a352537152713271703121303210) = box27958_7_gram4_run0 :=
  box27958_7_gram4_run0_eq

def box27958_7_gram4 : Tree 12 := .close 17 0xa532537152713270213073b8a2b6ba53b753b253a352537152713271703121303210
private theorem box27958_7_gram4_checked : box27958_7_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27958_7_gram4_run (by decide +kernel)

private def box27958_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram3_right.bind (run row27958Orientation.signs 32 0xa05450a3a593a053a543a092a072a3529271527153414031213032103297a2b692a5a795a395978391739073ba53b253a2539253a543a352957153714371527132715071703121303210))).map Grid.toRows)
private def box27958_7_gram5_run0 : Option (Grid 12) := box27958_7_gram5_run0Rows.map Grid.ofRows
private theorem box27958_7_gram5_run0_eq : (box27958_7_gram3_right.bind (run row27958Orientation.signs 32 0xa05450a3a593a053a543a092a072a3529271527153414031213032103297a2b692a5a795a395978391739073ba53b253a2539253a543a352957153714371527132715071703121303210)) = box27958_7_gram5_run0 := by decide +kernel

private def box27958_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram5_run0.bind (run row27958Orientation.signs 5 0xa05450a3a593a053a543))).map Grid.toRows)
private def box27958_7_gram5_run32 : Option (Grid 12) := box27958_7_gram5_run32Rows.map Grid.ofRows
private theorem box27958_7_gram5_run32_eq : (box27958_7_gram5_run0.bind (run row27958Orientation.signs 5 0xa05450a3a593a053a543)) = box27958_7_gram5_run32 := by decide +kernel

private theorem box27958_7_gram5_run : box27958_7_gram3_right.bind (run row27958Orientation.signs 37 0xa05450a3a593a053a543a092a072a3529271527153414031213032103297a2b692a5a795a395978391739073ba53b253a2539253a543a352957153714371527132715071703121303210) = box27958_7_gram5_run32 :=
  run_from_eq row27958Orientation.signs 32 5 0xa05450a3a593a053a543a092a072a3529271527153414031213032103297a2b692a5a795a395978391739073ba53b253a2539253a543a352957153714371527132715071703121303210 box27958_7_gram5_run0_eq (box27958_7_gram5_run32_eq)

def box27958_7_gram5 : Tree 12 := .close 37 0xa05450a3a593a053a543a092a072a3529271527153414031213032103297a2b692a5a795a395978391739073ba53b253a2539253a543a352957153714371527132715071703121303210
private theorem box27958_7_gram5_checked : box27958_7_gram5.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27958_7_gram5_run (by decide +kernel)

def box27958_7_gram3 : Tree 12 := .split 53 0x32a5a395a2532130321095b8528732a5a253a352857152712130321081932130321032a5a395917595b852878571827121308193a253a39591759571321095b885718193917595715341213095b89573917391438571437195b894b843759783b9738173b75353713271 3 7 (86556020139996) box27958_7_gram4 box27958_7_gram5
private theorem box27958_7_gram3_checked : box27958_7_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27958_7_gram3_run box27958_7_gram3_left_eq box27958_7_gram3_right_eq box27958_7_gram4_checked box27958_7_gram5_checked

def box27958_7_gram1 : Tree 12 := .split 0 0x0 3 7 (68265267474020) box27958_7_gram2 box27958_7_gram3
private theorem box27958_7_gram1_checked : box27958_7_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_7_gram1_run box27958_7_gram1_left_eq box27958_7_gram1_right_eq box27958_7_gram2_checked box27958_7_gram3_checked

private def box27958_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b6a295b47584759283b97395738273ba53b753b2539572a352853253718271527142717321532121303210978392734251732121303210928321733271))).map Grid.toRows)
private def box27958_7_gram6_run0 : Option (Grid 12) := box27958_7_gram6_run0Rows.map Grid.ofRows
private theorem box27958_7_gram6_run0_eq : (box27958_7_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b6a295b47584759283b97395738273ba53b753b2539572a352853253718271527142717321532121303210978392734251732121303210928321733271)) = box27958_7_gram6_run0 := by decide +kernel

private def box27958_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_7_gram6_run0.bind (run row27958Orientation.signs 1 0x42a9))).map Grid.toRows)
private def box27958_7_gram6_run32 : Option (Grid 12) := box27958_7_gram6_run32Rows.map Grid.ofRows
private theorem box27958_7_gram6_run32_eq : (box27958_7_gram6_run0.bind (run row27958Orientation.signs 1 0x42a9)) = box27958_7_gram6_run32 := by decide +kernel

private theorem box27958_7_gram6_run : box27958_7_gram0_right.bind (run row27958Orientation.signs 33 0x42a994b8a2b6a295b47584759283b97395738273ba53b753b2539572a352853253718271527142717321532121303210978392734251732121303210928321733271) = box27958_7_gram6_run32 :=
  run_from_eq row27958Orientation.signs 32 1 0x42a994b8a2b6a295b47584759283b97395738273ba53b753b2539572a352853253718271527142717321532121303210978392734251732121303210928321733271 box27958_7_gram6_run0_eq (box27958_7_gram6_run32_eq)

def box27958_7_gram6 : Tree 12 := .close 33 0x42a994b8a2b6a295b47584759283b97395738273ba53b753b2539572a352853253718271527142717321532121303210978392734251732121303210928321733271
private theorem box27958_7_gram6_checked : box27958_7_gram6.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_7_gram6_run (by decide +kernel)

def box27958_7_gram0 : Tree 12 := .split 5 0x32102150857173518541 3 7 (104846772805973) box27958_7_gram1 box27958_7_gram6
private theorem box27958_7_gram0_checked : box27958_7_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_7_start = true :=
  Tree.checkToFrom_split_eq box27958_7_gram0_run box27958_7_gram0_left_eq box27958_7_gram0_right_eq box27958_7_gram1_checked box27958_7_gram6_checked

def box27958_7 : CoherenceTree 12 := .box box27958_7_gram0

theorem box27958_7_checked : box27958_7.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27958_7_gram0)
    box27958_7_start_eq box27958_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

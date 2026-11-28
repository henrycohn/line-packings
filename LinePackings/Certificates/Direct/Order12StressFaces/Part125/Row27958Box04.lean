module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27958_4_start : Option (Grid 12) := box27958_4_startRows.map Grid.ofRows
private theorem box27958_4_start_eq : (some (angleStart row27958Pattern row27958Cuts (207482242207841, 207851678114774))) = box27958_4_start := by decide +kernel

private def box27958_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_start.bind (run row27958Orientation.signs 6 0x321021509583857173518541))).map Grid.toRows)
private def box27958_4_gram0_run0 : Option (Grid 12) := box27958_4_gram0_run0Rows.map Grid.ofRows
private theorem box27958_4_gram0_run0_eq : (box27958_4_start.bind (run row27958Orientation.signs 6 0x321021509583857173518541)) = box27958_4_gram0_run0 := by decide +kernel

private theorem box27958_4_gram0_run : box27958_4_start.bind (run row27958Orientation.signs 6 0x321021509583857173518541) = box27958_4_gram0_run0 :=
  box27958_4_gram0_run0_eq

private def box27958_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_4_gram0_run0 0 0 3 7 (104667230148208) false).map Grid.toRows)
private def box27958_4_gram0_left : Option (Grid 12) := box27958_4_gram0_leftRows.map Grid.ofRows
private theorem box27958_4_gram0_left_eq : splitChild? row27958Orientation.signs box27958_4_gram0_run0 0 0 3 7 (104667230148208) false = box27958_4_gram0_left := by decide +kernel

private def box27958_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_4_gram0_run0 0 0 3 7 (104667230148208) true).map Grid.toRows)
private def box27958_4_gram0_right : Option (Grid 12) := box27958_4_gram0_rightRows.map Grid.ofRows
private theorem box27958_4_gram0_right_eq : splitChild? row27958Orientation.signs box27958_4_gram0_run0 0 0 3 7 (104667230148208) true = box27958_4_gram0_right := by decide +kernel

private theorem box27958_4_gram1_run : box27958_4_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_4_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_4_gram0_left

private def box27958_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_4_gram0_left 0 0 3 7 (66632705274275) false).map Grid.toRows)
private def box27958_4_gram1_left : Option (Grid 12) := box27958_4_gram1_leftRows.map Grid.ofRows
private theorem box27958_4_gram1_left_eq : splitChild? row27958Orientation.signs box27958_4_gram0_left 0 0 3 7 (66632705274275) false = box27958_4_gram1_left := by decide +kernel

private def box27958_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_4_gram0_left 0 0 3 7 (66632705274275) true).map Grid.toRows)
private def box27958_4_gram1_right : Option (Grid 12) := box27958_4_gram1_rightRows.map Grid.ofRows
private theorem box27958_4_gram1_right_eq : splitChild? row27958Orientation.signs box27958_4_gram0_left 0 0 3 7 (66632705274275) true = box27958_4_gram1_right := by decide +kernel

private def box27958_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371))).map Grid.toRows)
private def box27958_4_gram2_run0 : Option (Grid 12) := box27958_4_gram2_run0Rows.map Grid.ofRows
private theorem box27958_4_gram2_run0_eq : (box27958_4_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371)) = box27958_4_gram2_run0 := by decide +kernel

private theorem box27958_4_gram2_run : box27958_4_gram1_left.bind (run row27958Orientation.signs 3 0xb783b7535371) = box27958_4_gram2_run0 :=
  box27958_4_gram2_run0_eq

def box27958_4_gram2 : Tree 12 := .close 3 0xb783b7535371
private theorem box27958_4_gram2_checked : box27958_4_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_4_gram2_run (by decide +kernel)

private def box27958_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_gram1_right.bind (run row27958Orientation.signs 32 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a35285718471527121303210b39832a5a3958193b973b753a25353414031213095b8b39832a5a39591759573917385714371327095b8437597839183b9738173b753537150717031))).map Grid.toRows)
private def box27958_4_gram3_run0 : Option (Grid 12) := box27958_4_gram3_run0Rows.map Grid.ofRows
private theorem box27958_4_gram3_run0_eq : (box27958_4_gram1_right.bind (run row27958Orientation.signs 32 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a35285718471527121303210b39832a5a3958193b973b753a25353414031213095b8b39832a5a39591759573917385714371327095b8437597839183b9738173b753537150717031)) = box27958_4_gram3_run0 := by decide +kernel

private def box27958_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_gram3_run0.bind (run row27958Orientation.signs 21 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a352857184715271))).map Grid.toRows)
private def box27958_4_gram3_run32 : Option (Grid 12) := box27958_4_gram3_run32Rows.map Grid.ofRows
private theorem box27958_4_gram3_run32_eq : (box27958_4_gram3_run0.bind (run row27958Orientation.signs 21 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a352857184715271)) = box27958_4_gram3_run32 := by decide +kernel

private theorem box27958_4_gram3_run : box27958_4_gram1_right.bind (run row27958Orientation.signs 53 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a35285718471527121303210b39832a5a3958193b973b753a25353414031213095b8b39832a5a39591759573917385714371327095b8437597839183b9738173b753537150717031) = box27958_4_gram3_run32 :=
  run_from_eq row27958Orientation.signs 32 21 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a35285718471527121303210b39832a5a3958193b973b753a25353414031213095b8b39832a5a39591759573917385714371327095b8437597839183b9738173b753537150717031 box27958_4_gram3_run0_eq (box27958_4_gram3_run32_eq)

def box27958_4_gram3 : Tree 12 := .close 53 0xa05450a3a593a053a072a35252712130321095b8a2b632a5a784ba53a753b253a253a35285718471527121303210b39832a5a3958193b973b753a25353414031213095b8b39832a5a39591759573917385714371327095b8437597839183b9738173b753537150717031
private theorem box27958_4_gram3_checked : box27958_4_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_4_gram3_run (by decide +kernel)

def box27958_4_gram1 : Tree 12 := .split 0 0x0 3 7 (66632705274275) box27958_4_gram2 box27958_4_gram3
private theorem box27958_4_gram1_checked : box27958_4_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_4_gram1_run box27958_4_gram1_left_eq box27958_4_gram1_right_eq box27958_4_gram2_checked box27958_4_gram3_checked

private def box27958_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_gram0_right.bind (run row27958Orientation.signs 32 0xa054a5939573a352a05252715321502121303210a2b6a295a0959783928395738273ba53b253a053a043a35282715271732153214350954021303210a265a05497835271405173215021213032102173504343713271))).map Grid.toRows)
private def box27958_4_gram4_run0 : Option (Grid 12) := box27958_4_gram4_run0Rows.map Grid.ofRows
private theorem box27958_4_gram4_run0_eq : (box27958_4_gram0_right.bind (run row27958Orientation.signs 32 0xa054a5939573a352a05252715321502121303210a2b6a295a0959783928395738273ba53b253a053a043a35282715271732153214350954021303210a265a05497835271405173215021213032102173504343713271)) = box27958_4_gram4_run0 := by decide +kernel

private def box27958_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_4_gram4_run0.bind (run row27958Orientation.signs 11 0xa054a5939573a352a05252715321502121303210a2b6))).map Grid.toRows)
private def box27958_4_gram4_run32 : Option (Grid 12) := box27958_4_gram4_run32Rows.map Grid.ofRows
private theorem box27958_4_gram4_run32_eq : (box27958_4_gram4_run0.bind (run row27958Orientation.signs 11 0xa054a5939573a352a05252715321502121303210a2b6)) = box27958_4_gram4_run32 := by decide +kernel

private theorem box27958_4_gram4_run : box27958_4_gram0_right.bind (run row27958Orientation.signs 43 0xa054a5939573a352a05252715321502121303210a2b6a295a0959783928395738273ba53b253a053a043a35282715271732153214350954021303210a265a05497835271405173215021213032102173504343713271) = box27958_4_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 11 0xa054a5939573a352a05252715321502121303210a2b6a295a0959783928395738273ba53b253a053a043a35282715271732153214350954021303210a265a05497835271405173215021213032102173504343713271 box27958_4_gram4_run0_eq (box27958_4_gram4_run32_eq)

def box27958_4_gram4 : Tree 12 := .close 43 0xa054a5939573a352a05252715321502121303210a2b6a295a0959783928395738273ba53b253a053a043a35282715271732153214350954021303210a265a05497835271405173215021213032102173504343713271
private theorem box27958_4_gram4_checked : box27958_4_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_4_gram4_run (by decide +kernel)

def box27958_4_gram0 : Tree 12 := .split 6 0x321021509583857173518541 3 7 (104667230148208) box27958_4_gram1 box27958_4_gram4
private theorem box27958_4_gram0_checked : box27958_4_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_4_start = true :=
  Tree.checkToFrom_split_eq box27958_4_gram0_run box27958_4_gram0_left_eq box27958_4_gram0_right_eq box27958_4_gram1_checked box27958_4_gram4_checked

def box27958_4 : CoherenceTree 12 := .box box27958_4_gram0

theorem box27958_4_checked : box27958_4.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27958_4_gram0)
    box27958_4_start_eq box27958_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

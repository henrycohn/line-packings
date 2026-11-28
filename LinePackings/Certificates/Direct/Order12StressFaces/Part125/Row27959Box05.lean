module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27959_5_start : Option (Grid 12) := box27959_5_startRows.map Grid.ofRows
private theorem box27959_5_start_eq : (some (angleStart row27959Pattern row27959Cuts (207482242207841, 207851678114774))) = box27959_5_start := by decide +kernel

private def box27959_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_start.bind (run row27959Orientation.signs 6 0x321021507398502197a8a781))).map Grid.toRows)
private def box27959_5_gram0_run0 : Option (Grid 12) := box27959_5_gram0_run0Rows.map Grid.ofRows
private theorem box27959_5_gram0_run0_eq : (box27959_5_start.bind (run row27959Orientation.signs 6 0x321021507398502197a8a781)) = box27959_5_gram0_run0 := by decide +kernel

private theorem box27959_5_gram0_run : box27959_5_start.bind (run row27959Orientation.signs 6 0x321021507398502197a8a781) = box27959_5_gram0_run0 :=
  box27959_5_gram0_run0_eq

private def box27959_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram0_run0 0 0 3 7 (94294106172398) false).map Grid.toRows)
private def box27959_5_gram0_left : Option (Grid 12) := box27959_5_gram0_leftRows.map Grid.ofRows
private theorem box27959_5_gram0_left_eq : splitChild? row27959Orientation.signs box27959_5_gram0_run0 0 0 3 7 (94294106172398) false = box27959_5_gram0_left := by decide +kernel

private def box27959_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram0_run0 0 0 3 7 (94294106172398) true).map Grid.toRows)
private def box27959_5_gram0_right : Option (Grid 12) := box27959_5_gram0_rightRows.map Grid.ofRows
private theorem box27959_5_gram0_right_eq : splitChild? row27959Orientation.signs box27959_5_gram0_run0 0 0 3 7 (94294106172398) true = box27959_5_gram0_right := by decide +kernel

private def box27959_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram0_left.bind (run row27959Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27959_5_gram1_run0 : Option (Grid 12) := box27959_5_gram1_run0Rows.map Grid.ofRows
private theorem box27959_5_gram1_run0_eq : (box27959_5_gram0_left.bind (run row27959Orientation.signs 2 0x43755371)) = box27959_5_gram1_run0 := by decide +kernel

private theorem box27959_5_gram1_run : box27959_5_gram0_left.bind (run row27959Orientation.signs 2 0x43755371) = box27959_5_gram1_run0 :=
  box27959_5_gram1_run0_eq

private def box27959_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram1_run0 0 0 3 7 (59349912518324) false).map Grid.toRows)
private def box27959_5_gram1_left : Option (Grid 12) := box27959_5_gram1_leftRows.map Grid.ofRows
private theorem box27959_5_gram1_left_eq : splitChild? row27959Orientation.signs box27959_5_gram1_run0 0 0 3 7 (59349912518324) false = box27959_5_gram1_left := by decide +kernel

private def box27959_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram1_run0 0 0 3 7 (59349912518324) true).map Grid.toRows)
private def box27959_5_gram1_right : Option (Grid 12) := box27959_5_gram1_rightRows.map Grid.ofRows
private theorem box27959_5_gram1_right_eq : splitChild? row27959Orientation.signs box27959_5_gram1_run0 0 0 3 7 (59349912518324) true = box27959_5_gram1_right := by decide +kernel

private def box27959_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram1_left.bind (run row27959Orientation.signs 30 0x90a4a053a052a0919471a2b6b27352739173ba53a35297813250a2b6b27352739173ba53b753a253a352534150414031327097839143437150717031))).map Grid.toRows)
private def box27959_5_gram2_run0 : Option (Grid 12) := box27959_5_gram2_run0Rows.map Grid.ofRows
private theorem box27959_5_gram2_run0_eq : (box27959_5_gram1_left.bind (run row27959Orientation.signs 30 0x90a4a053a052a0919471a2b6b27352739173ba53a35297813250a2b6b27352739173ba53b753a253a352534150414031327097839143437150717031)) = box27959_5_gram2_run0 := by decide +kernel

private theorem box27959_5_gram2_run : box27959_5_gram1_left.bind (run row27959Orientation.signs 30 0x90a4a053a052a0919471a2b6b27352739173ba53a35297813250a2b6b27352739173ba53b753a253a352534150414031327097839143437150717031) = box27959_5_gram2_run0 :=
  box27959_5_gram2_run0_eq

def box27959_5_gram2 : Tree 12 := .close 30 0x90a4a053a052a0919471a2b6b27352739173ba53a35297813250a2b6b27352739173ba53b753a253a352534150414031327097839143437150717031
private theorem box27959_5_gram2_checked : box27959_5_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_5_gram2_run (by decide +kernel)

private def box27959_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram1_right.bind (run row27959Orientation.signs 15 0x96b49471917384714271a0414031b8979287a18497838273817343717031))).map Grid.toRows)
private def box27959_5_gram3_run0 : Option (Grid 12) := box27959_5_gram3_run0Rows.map Grid.ofRows
private theorem box27959_5_gram3_run0_eq : (box27959_5_gram1_right.bind (run row27959Orientation.signs 15 0x96b49471917384714271a0414031b8979287a18497838273817343717031)) = box27959_5_gram3_run0 := by decide +kernel

private theorem box27959_5_gram3_run : box27959_5_gram1_right.bind (run row27959Orientation.signs 15 0x96b49471917384714271a0414031b8979287a18497838273817343717031) = box27959_5_gram3_run0 :=
  box27959_5_gram3_run0_eq

private def box27959_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram3_run0 0 0 3 7 (76822009345361) false).map Grid.toRows)
private def box27959_5_gram3_left : Option (Grid 12) := box27959_5_gram3_leftRows.map Grid.ofRows
private theorem box27959_5_gram3_left_eq : splitChild? row27959Orientation.signs box27959_5_gram3_run0 0 0 3 7 (76822009345361) false = box27959_5_gram3_left := by decide +kernel

private def box27959_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_5_gram3_run0 0 0 3 7 (76822009345361) true).map Grid.toRows)
private def box27959_5_gram3_right : Option (Grid 12) := box27959_5_gram3_rightRows.map Grid.ofRows
private theorem box27959_5_gram3_right_eq : splitChild? row27959Orientation.signs box27959_5_gram3_run0 0 0 3 7 (76822009345361) true = box27959_5_gram3_right := by decide +kernel

private def box27959_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram3_left.bind (run row27959Orientation.signs 32 0xa09494a2a072a74292a1a791a281947182714271403121909270a2b692b6b2a6ba84a18497839083b873b273917381738073b753b453a2534253a3525371437170313270))).map Grid.toRows)
private def box27959_5_gram4_run0 : Option (Grid 12) := box27959_5_gram4_run0Rows.map Grid.ofRows
private theorem box27959_5_gram4_run0_eq : (box27959_5_gram3_left.bind (run row27959Orientation.signs 32 0xa09494a2a072a74292a1a791a281947182714271403121909270a2b692b6b2a6ba84a18497839083b873b273917381738073b753b453a2534253a3525371437170313270)) = box27959_5_gram4_run0 := by decide +kernel

private def box27959_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram4_run0.bind (run row27959Orientation.signs 2 0xa09494a2))).map Grid.toRows)
private def box27959_5_gram4_run32 : Option (Grid 12) := box27959_5_gram4_run32Rows.map Grid.ofRows
private theorem box27959_5_gram4_run32_eq : (box27959_5_gram4_run0.bind (run row27959Orientation.signs 2 0xa09494a2)) = box27959_5_gram4_run32 := by decide +kernel

private theorem box27959_5_gram4_run : box27959_5_gram3_left.bind (run row27959Orientation.signs 34 0xa09494a2a072a74292a1a791a281947182714271403121909270a2b692b6b2a6ba84a18497839083b873b273917381738073b753b453a2534253a3525371437170313270) = box27959_5_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 2 0xa09494a2a072a74292a1a791a281947182714271403121909270a2b692b6b2a6ba84a18497839083b873b273917381738073b753b453a2534253a3525371437170313270 box27959_5_gram4_run0_eq (box27959_5_gram4_run32_eq)

def box27959_5_gram4 : Tree 12 := .close 34 0xa09494a2a072a74292a1a791a281947182714271403121909270a2b692b6b2a6ba84a18497839083b873b273917381738073b753b453a2534253a3525371437170313270
private theorem box27959_5_gram4_checked : box27959_5_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27959_5_gram4_run (by decide +kernel)

private def box27959_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram3_right.bind (run row27959Orientation.signs 32 0xa054a5939573a072a352a781a28182715271a34153414031219092703270a2b692b6b2a696b4ba84a284a184a08497839483b873b27382739173817390738073b753b453a25342535043a352537143713271507170313270))).map Grid.toRows)
private def box27959_5_gram5_run0 : Option (Grid 12) := box27959_5_gram5_run0Rows.map Grid.ofRows
private theorem box27959_5_gram5_run0_eq : (box27959_5_gram3_right.bind (run row27959Orientation.signs 32 0xa054a5939573a072a352a781a28182715271a34153414031219092703270a2b692b6b2a696b4ba84a284a184a08497839483b873b27382739173817390738073b753b453a25342535043a352537143713271507170313270)) = box27959_5_gram5_run0 := by decide +kernel

private def box27959_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram5_run0.bind (run row27959Orientation.signs 12 0xa054a5939573a072a352a781a28182715271a34153414031))).map Grid.toRows)
private def box27959_5_gram5_run32 : Option (Grid 12) := box27959_5_gram5_run32Rows.map Grid.ofRows
private theorem box27959_5_gram5_run32_eq : (box27959_5_gram5_run0.bind (run row27959Orientation.signs 12 0xa054a5939573a072a352a781a28182715271a34153414031)) = box27959_5_gram5_run32 := by decide +kernel

private theorem box27959_5_gram5_run : box27959_5_gram3_right.bind (run row27959Orientation.signs 44 0xa054a5939573a072a352a781a28182715271a34153414031219092703270a2b692b6b2a696b4ba84a284a184a08497839483b873b27382739173817390738073b753b453a25342535043a352537143713271507170313270) = box27959_5_gram5_run32 :=
  run_from_eq row27959Orientation.signs 32 12 0xa054a5939573a072a352a781a28182715271a34153414031219092703270a2b692b6b2a696b4ba84a284a184a08497839483b873b27382739173817390738073b753b453a25342535043a352537143713271507170313270 box27959_5_gram5_run0_eq (box27959_5_gram5_run32_eq)

def box27959_5_gram5 : Tree 12 := .close 44 0xa054a5939573a072a352a781a28182715271a34153414031219092703270a2b692b6b2a696b4ba84a284a184a08497839483b873b27382739173817390738073b753b453a25342535043a352537143713271507170313270
private theorem box27959_5_gram5_checked : box27959_5_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27959_5_gram5_run (by decide +kernel)

def box27959_5_gram3 : Tree 12 := .split 15 0x96b49471917384714271a0414031b8979287a18497838273817343717031 3 7 (76822009345361) box27959_5_gram4 box27959_5_gram5
private theorem box27959_5_gram3_checked : box27959_5_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_5_gram3_run box27959_5_gram3_left_eq box27959_5_gram3_right_eq box27959_5_gram4_checked box27959_5_gram5_checked

def box27959_5_gram1 : Tree 12 := .split 2 0x43755371 3 7 (59349912518324) box27959_5_gram2 box27959_5_gram3
private theorem box27959_5_gram1_checked : box27959_5_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_5_gram1_run box27959_5_gram1_left_eq box27959_5_gram1_right_eq box27959_5_gram2_checked box27959_5_gram3_checked

private def box27959_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_5_gram0_right.bind (run row27959Orientation.signs 28 0x21a8a2b6a18482738173ba53b253a352a152a2818471537182715271a341213032107398a184978381732130321073989783217343713271))).map Grid.toRows)
private def box27959_5_gram6_run0 : Option (Grid 12) := box27959_5_gram6_run0Rows.map Grid.ofRows
private theorem box27959_5_gram6_run0_eq : (box27959_5_gram0_right.bind (run row27959Orientation.signs 28 0x21a8a2b6a18482738173ba53b253a352a152a2818471537182715271a341213032107398a184978381732130321073989783217343713271)) = box27959_5_gram6_run0 := by decide +kernel

private theorem box27959_5_gram6_run : box27959_5_gram0_right.bind (run row27959Orientation.signs 28 0x21a8a2b6a18482738173ba53b253a352a152a2818471537182715271a341213032107398a184978381732130321073989783217343713271) = box27959_5_gram6_run0 :=
  box27959_5_gram6_run0_eq

def box27959_5_gram6 : Tree 12 := .close 28 0x21a8a2b6a18482738173ba53b253a352a152a2818471537182715271a341213032107398a184978381732130321073989783217343713271
private theorem box27959_5_gram6_checked : box27959_5_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_5_gram6_run (by decide +kernel)

def box27959_5_gram0 : Tree 12 := .split 6 0x321021507398502197a8a781 3 7 (94294106172398) box27959_5_gram1 box27959_5_gram6
private theorem box27959_5_gram0_checked : box27959_5_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_5_start = true :=
  Tree.checkToFrom_split_eq box27959_5_gram0_run box27959_5_gram0_left_eq box27959_5_gram0_right_eq box27959_5_gram1_checked box27959_5_gram6_checked

def box27959_5 : CoherenceTree 12 := .box box27959_5_gram0

theorem box27959_5_checked : box27959_5.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27959_5_gram0)
    box27959_5_start_eq box27959_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

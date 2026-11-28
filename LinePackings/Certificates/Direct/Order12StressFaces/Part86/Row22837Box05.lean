module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22837_5_start : Option (Grid 12) := box22837_5_startRows.map Grid.ofRows
private theorem box22837_5_start_eq : (some (angleStart row22837Pattern row22837Cuts (207851678114774, 208221114021707))) = box22837_5_start := by decide +kernel

private def box22837_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_start.bind (run row22837Orientation.signs 13 0xa184503150212130321064a9a187215343815371853121303210))).map Grid.toRows)
private def box22837_5_gram0_run0 : Option (Grid 12) := box22837_5_gram0_run0Rows.map Grid.ofRows
private theorem box22837_5_gram0_run0_eq : (box22837_5_start.bind (run row22837Orientation.signs 13 0xa184503150212130321064a9a187215343815371853121303210)) = box22837_5_gram0_run0 := by decide +kernel

private theorem box22837_5_gram0_run : box22837_5_start.bind (run row22837Orientation.signs 13 0xa184503150212130321064a9a187215343815371853121303210) = box22837_5_gram0_run0 :=
  box22837_5_gram0_run0_eq

private def box22837_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_5_gram0_run0 0 0 3 4 (117298682047849) false).map Grid.toRows)
private def box22837_5_gram0_left : Option (Grid 12) := box22837_5_gram0_leftRows.map Grid.ofRows
private theorem box22837_5_gram0_left_eq : splitChild? row22837Orientation.signs box22837_5_gram0_run0 0 0 3 4 (117298682047849) false = box22837_5_gram0_left := by decide +kernel

private def box22837_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_5_gram0_run0 0 0 3 4 (117298682047849) true).map Grid.toRows)
private def box22837_5_gram0_right : Option (Grid 12) := box22837_5_gram0_rightRows.map Grid.ofRows
private theorem box22837_5_gram0_right_eq : splitChild? row22837Orientation.signs box22837_5_gram0_run0 0 0 3 4 (117298682047849) true = box22837_5_gram0_right := by decide +kernel

private def box22837_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_gram0_left.bind (run row22837Orientation.signs 32 0xa541546065baa5b6a6b565a26052a64065baa6b565a2a5326490a6403210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431))).map Grid.toRows)
private def box22837_5_gram1_run0 : Option (Grid 12) := box22837_5_gram1_run0Rows.map Grid.ofRows
private theorem box22837_5_gram1_run0_eq : (box22837_5_gram0_left.bind (run row22837Orientation.signs 32 0xa541546065baa5b6a6b565a26052a64065baa6b565a2a5326490a6403210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431)) = box22837_5_gram1_run0 := by decide +kernel

private def box22837_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_gram1_run0.bind (run row22837Orientation.signs 4 0xa541546065baa5b6))).map Grid.toRows)
private def box22837_5_gram1_run32 : Option (Grid 12) := box22837_5_gram1_run32Rows.map Grid.ofRows
private theorem box22837_5_gram1_run32_eq : (box22837_5_gram1_run0.bind (run row22837Orientation.signs 4 0xa541546065baa5b6)) = box22837_5_gram1_run32 := by decide +kernel

private theorem box22837_5_gram1_run : box22837_5_gram0_left.bind (run row22837Orientation.signs 36 0xa541546065baa5b6a6b565a26052a64065baa6b565a2a5326490a6403210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431) = box22837_5_gram1_run32 :=
  run_from_eq row22837Orientation.signs 32 4 0xa541546065baa5b6a6b565a26052a64065baa6b565a2a5326490a6403210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431 box22837_5_gram1_run0_eq (box22837_5_gram1_run32_eq)

def box22837_5_gram1 : Tree 12 := .close 36 0xa541546065baa5b6a6b565a26052a64065baa6b565a2a5326490a6403210a0842153a0518051a3415031403121303210857421534351534164902130321054872153a54185415431
private theorem box22837_5_gram1_checked : box22837_5_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_5_gram1_run (by decide +kernel)

private def box22837_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_gram0_right.bind (run row22837Orientation.signs 23 0x3210b17521537532213032102153213032102153213032102153a05164902130321073842153a532a34140313210))).map Grid.toRows)
private def box22837_5_gram2_run0 : Option (Grid 12) := box22837_5_gram2_run0Rows.map Grid.ofRows
private theorem box22837_5_gram2_run0_eq : (box22837_5_gram0_right.bind (run row22837Orientation.signs 23 0x3210b17521537532213032102153213032102153213032102153a05164902130321073842153a532a34140313210)) = box22837_5_gram2_run0 := by decide +kernel

private theorem box22837_5_gram2_run : box22837_5_gram0_right.bind (run row22837Orientation.signs 23 0x3210b17521537532213032102153213032102153213032102153a05164902130321073842153a532a34140313210) = box22837_5_gram2_run0 :=
  box22837_5_gram2_run0_eq

private def box22837_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_5_gram2_run0 0 0 3 4 (143698185898042) false).map Grid.toRows)
private def box22837_5_gram2_left : Option (Grid 12) := box22837_5_gram2_leftRows.map Grid.ofRows
private theorem box22837_5_gram2_left_eq : splitChild? row22837Orientation.signs box22837_5_gram2_run0 0 0 3 4 (143698185898042) false = box22837_5_gram2_left := by decide +kernel

private def box22837_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_5_gram2_run0 0 0 3 4 (143698185898042) true).map Grid.toRows)
private def box22837_5_gram2_right : Option (Grid 12) := box22837_5_gram2_rightRows.map Grid.ofRows
private theorem box22837_5_gram2_right_eq : splitChild? row22837Orientation.signs box22837_5_gram2_run0 0 0 3 4 (143698185898042) true = box22837_5_gram2_right := by decide +kernel

private def box22837_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_gram2_left.bind (run row22837Orientation.signs 27 0xa6b3a69363baa6b9b3a9a9b6a3b6b9a6b9a3a640634063bab3a9b9a6b375a67475326490a940a6407384a08490438043b341a3414031))).map Grid.toRows)
private def box22837_5_gram3_run0 : Option (Grid 12) := box22837_5_gram3_run0Rows.map Grid.ofRows
private theorem box22837_5_gram3_run0_eq : (box22837_5_gram2_left.bind (run row22837Orientation.signs 27 0xa6b3a69363baa6b9b3a9a9b6a3b6b9a6b9a3a640634063bab3a9b9a6b375a67475326490a940a6407384a08490438043b341a3414031)) = box22837_5_gram3_run0 := by decide +kernel

private theorem box22837_5_gram3_run : box22837_5_gram2_left.bind (run row22837Orientation.signs 27 0xa6b3a69363baa6b9b3a9a9b6a3b6b9a6b9a3a640634063bab3a9b9a6b375a67475326490a940a6407384a08490438043b341a3414031) = box22837_5_gram3_run0 :=
  box22837_5_gram3_run0_eq

def box22837_5_gram3 : Tree 12 := .close 27 0xa6b3a69363baa6b9b3a9a9b6a3b6b9a6b9a3a640634063bab3a9b9a6b375a67475326490a940a6407384a08490438043b341a3414031
private theorem box22837_5_gram3_checked : box22837_5_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box22837_5_gram3_run (by decide +kernel)

private def box22837_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_5_gram2_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_5_gram4_run0 : Option (Grid 12) := box22837_5_gram4_run0Rows.map Grid.ofRows
private theorem box22837_5_gram4_run0_eq : (box22837_5_gram2_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_5_gram4_run0 := by decide +kernel

private theorem box22837_5_gram4_run : box22837_5_gram2_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_5_gram4_run0 :=
  box22837_5_gram4_run0_eq

def box22837_5_gram4 : Tree 12 := .close 1 0x8043
private theorem box22837_5_gram4_checked : box22837_5_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box22837_5_gram4_run (by decide +kernel)

def box22837_5_gram2 : Tree 12 := .split 23 0x3210b17521537532213032102153213032102153213032102153a05164902130321073842153a532a34140313210 3 4 (143698185898042) box22837_5_gram3 box22837_5_gram4
private theorem box22837_5_gram2_checked : box22837_5_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_5_gram2_run box22837_5_gram2_left_eq box22837_5_gram2_right_eq box22837_5_gram3_checked box22837_5_gram4_checked

def box22837_5_gram0 : Tree 12 := .split 13 0xa184503150212130321064a9a187215343815371853121303210 3 4 (117298682047849) box22837_5_gram1 box22837_5_gram2
private theorem box22837_5_gram0_checked : box22837_5_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_5_start = true :=
  Tree.checkToFrom_split_eq box22837_5_gram0_run box22837_5_gram0_left_eq box22837_5_gram0_right_eq box22837_5_gram1_checked box22837_5_gram2_checked

def box22837_5 : CoherenceTree 12 := .box box22837_5_gram0

theorem box22837_5_checked : box22837_5.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22837_5_gram0)
    box22837_5_start_eq box22837_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

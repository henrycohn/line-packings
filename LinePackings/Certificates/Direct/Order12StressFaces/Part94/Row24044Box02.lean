module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box24044_2_start : Option (Grid 12) := box24044_2_startRows.map Grid.ofRows
private theorem box24044_2_start_eq : (some (angleStart row24044Pattern row24044Cuts (206004498580110, 206743370393976))) = box24044_2_start := by decide +kernel

private def box24044_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_start.bind (run row24044Orientation.signs 14 0x80515021324021303210a3854385a875a39485b184b18451b0412140))).map Grid.toRows)
private def box24044_2_gram0_run0 : Option (Grid 12) := box24044_2_gram0_run0Rows.map Grid.ofRows
private theorem box24044_2_gram0_run0_eq : (box24044_2_start.bind (run row24044Orientation.signs 14 0x80515021324021303210a3854385a875a39485b184b18451b0412140)) = box24044_2_gram0_run0 := by decide +kernel

private theorem box24044_2_gram0_run : box24044_2_start.bind (run row24044Orientation.signs 14 0x80515021324021303210a3854385a875a39485b184b18451b0412140) = box24044_2_gram0_run0 :=
  box24044_2_gram0_run0_eq

private def box24044_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram0_run0 0 0 3 11 (-131183010542741) false).map Grid.toRows)
private def box24044_2_gram0_left : Option (Grid 12) := box24044_2_gram0_leftRows.map Grid.ofRows
private theorem box24044_2_gram0_left_eq : splitChild? row24044Orientation.signs box24044_2_gram0_run0 0 0 3 11 (-131183010542741) false = box24044_2_gram0_left := by decide +kernel

private def box24044_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram0_run0 0 0 3 11 (-131183010542741) true).map Grid.toRows)
private def box24044_2_gram0_right : Option (Grid 12) := box24044_2_gram0_rightRows.map Grid.ofRows
private theorem box24044_2_gram0_right_eq : splitChild? row24044Orientation.signs box24044_2_gram0_run0 0 0 3 11 (-131183010542741) true = box24044_2_gram0_right := by decide +kernel

private def box24044_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram0_left.bind (run row24044Orientation.signs 32 0x4253924395b1a241b690924032402130a185a87585b48493918342532153904380b1405198b391b350b13240b354b0834253954343b8b35453b1b03143212130))).map Grid.toRows)
private def box24044_2_gram1_run0 : Option (Grid 12) := box24044_2_gram1_run0Rows.map Grid.ofRows
private theorem box24044_2_gram1_run0_eq : (box24044_2_gram0_left.bind (run row24044Orientation.signs 32 0x4253924395b1a241b690924032402130a185a87585b48493918342532153904380b1405198b391b350b13240b354b0834253954343b8b35453b1b03143212130)) = box24044_2_gram1_run0 := by decide +kernel

private theorem box24044_2_gram1_run : box24044_2_gram0_left.bind (run row24044Orientation.signs 32 0x4253924395b1a241b690924032402130a185a87585b48493918342532153904380b1405198b391b350b13240b354b0834253954343b8b35453b1b03143212130) = box24044_2_gram1_run0 :=
  box24044_2_gram1_run0_eq

private def box24044_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram1_run0 0 0 3 11 (-149326843049360) false).map Grid.toRows)
private def box24044_2_gram1_left : Option (Grid 12) := box24044_2_gram1_leftRows.map Grid.ofRows
private theorem box24044_2_gram1_left_eq : splitChild? row24044Orientation.signs box24044_2_gram1_run0 0 0 3 11 (-149326843049360) false = box24044_2_gram1_left := by decide +kernel

private def box24044_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram1_run0 0 0 3 11 (-149326843049360) true).map Grid.toRows)
private def box24044_2_gram1_right : Option (Grid 12) := box24044_2_gram1_rightRows.map Grid.ofRows
private theorem box24044_2_gram1_right_eq : splitChild? row24044Orientation.signs box24044_2_gram1_run0 0 0 3 11 (-149326843049360) true = box24044_2_gram1_right := by decide +kernel

private def box24044_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_2_gram2_run0 : Option (Grid 12) := box24044_2_gram2_run0Rows.map Grid.ofRows
private theorem box24044_2_gram2_run0_eq : (box24044_2_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_2_gram2_run0 := by decide +kernel

private theorem box24044_2_gram2_run : box24044_2_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_2_gram2_run0 :=
  box24044_2_gram2_run0_eq

def box24044_2_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_2_gram2_checked : box24044_2_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_2_gram2_run (by decide +kernel)

private def box24044_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram1_right.bind (run row24044Orientation.signs 20 0xa962a942a2419240213094a692a6a29690839243a143a942a34294b064b0a296a98598b380b3b083))).map Grid.toRows)
private def box24044_2_gram3_run0 : Option (Grid 12) := box24044_2_gram3_run0Rows.map Grid.ofRows
private theorem box24044_2_gram3_run0_eq : (box24044_2_gram1_right.bind (run row24044Orientation.signs 20 0xa962a942a2419240213094a692a6a29690839243a143a942a34294b064b0a296a98598b380b3b083)) = box24044_2_gram3_run0 := by decide +kernel

private theorem box24044_2_gram3_run : box24044_2_gram1_right.bind (run row24044Orientation.signs 20 0xa962a942a2419240213094a692a6a29690839243a143a942a34294b064b0a296a98598b380b3b083) = box24044_2_gram3_run0 :=
  box24044_2_gram3_run0_eq

def box24044_2_gram3 : Tree 12 := .close 20 0xa962a942a2419240213094a692a6a29690839243a143a942a34294b064b0a296a98598b380b3b083
private theorem box24044_2_gram3_checked : box24044_2_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box24044_2_gram3_run (by decide +kernel)

def box24044_2_gram1 : Tree 12 := .split 32 0x4253924395b1a241b690924032402130a185a87585b48493918342532153904380b1405198b391b350b13240b354b0834253954343b8b35453b1b03143212130 3 11 (-149326843049360) box24044_2_gram2 box24044_2_gram3
private theorem box24044_2_gram1_checked : box24044_2_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_2_gram1_run box24044_2_gram1_left_eq box24044_2_gram1_right_eq box24044_2_gram2_checked box24044_2_gram3_checked

private def box24044_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram0_right.bind (run row24044Orientation.signs 32 0x8253425350b140514321324021402130b083425350b13240b354b08342534051432132402130b35450b1432132402130b08342533240b3544253432121303240b051432150212130))).map Grid.toRows)
private def box24044_2_gram4_run0 : Option (Grid 12) := box24044_2_gram4_run0Rows.map Grid.ofRows
private theorem box24044_2_gram4_run0_eq : (box24044_2_gram0_right.bind (run row24044Orientation.signs 32 0x8253425350b140514321324021402130b083425350b13240b354b08342534051432132402130b35450b1432132402130b08342533240b3544253432121303240b051432150212130)) = box24044_2_gram4_run0 := by decide +kernel

private def box24044_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram4_run0.bind (run row24044Orientation.signs 4 0x8253425350b14051))).map Grid.toRows)
private def box24044_2_gram4_run32 : Option (Grid 12) := box24044_2_gram4_run32Rows.map Grid.ofRows
private theorem box24044_2_gram4_run32_eq : (box24044_2_gram4_run0.bind (run row24044Orientation.signs 4 0x8253425350b14051)) = box24044_2_gram4_run32 := by decide +kernel

private theorem box24044_2_gram4_run : box24044_2_gram0_right.bind (run row24044Orientation.signs 36 0x8253425350b140514321324021402130b083425350b13240b354b08342534051432132402130b35450b1432132402130b08342533240b3544253432121303240b051432150212130) = box24044_2_gram4_run32 :=
  run_from_eq row24044Orientation.signs 32 4 0x8253425350b140514321324021402130b083425350b13240b354b08342534051432132402130b35450b1432132402130b08342533240b3544253432121303240b051432150212130 box24044_2_gram4_run0_eq (box24044_2_gram4_run32_eq)

private def box24044_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram4_run32 0 0 3 11 (-113052038938862) false).map Grid.toRows)
private def box24044_2_gram4_left : Option (Grid 12) := box24044_2_gram4_leftRows.map Grid.ofRows
private theorem box24044_2_gram4_left_eq : splitChild? row24044Orientation.signs box24044_2_gram4_run32 0 0 3 11 (-113052038938862) false = box24044_2_gram4_left := by decide +kernel

private def box24044_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_2_gram4_run32 0 0 3 11 (-113052038938862) true).map Grid.toRows)
private def box24044_2_gram4_right : Option (Grid 12) := box24044_2_gram4_rightRows.map Grid.ofRows
private theorem box24044_2_gram4_right_eq : splitChild? row24044Orientation.signs box24044_2_gram4_run32 0 0 3 11 (-113052038938862) true = box24044_2_gram4_right := by decide +kernel

private def box24044_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram4_left.bind (run row24044Orientation.signs 32 0x738585b473a4a3948432743243b182b194b0a960a940b24032402140742043107385908382534253a043703285b184b1a0b140b1b031432132402130a185ba84a05498b381b380b3b0834253843240514321324021402130))).map Grid.toRows)
private def box24044_2_gram5_run0 : Option (Grid 12) := box24044_2_gram5_run0Rows.map Grid.ofRows
private theorem box24044_2_gram5_run0_eq : (box24044_2_gram4_left.bind (run row24044Orientation.signs 32 0x738585b473a4a3948432743243b182b194b0a960a940b24032402140742043107385908382534253a043703285b184b1a0b140b1b031432132402130a185ba84a05498b381b380b3b0834253843240514321324021402130)) = box24044_2_gram5_run0 := by decide +kernel

private def box24044_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram5_run0.bind (run row24044Orientation.signs 12 0x738585b473a4a3948432743243b182b194b0a960a940b240))).map Grid.toRows)
private def box24044_2_gram5_run32 : Option (Grid 12) := box24044_2_gram5_run32Rows.map Grid.ofRows
private theorem box24044_2_gram5_run32_eq : (box24044_2_gram5_run0.bind (run row24044Orientation.signs 12 0x738585b473a4a3948432743243b182b194b0a960a940b240)) = box24044_2_gram5_run32 := by decide +kernel

private theorem box24044_2_gram5_run : box24044_2_gram4_left.bind (run row24044Orientation.signs 44 0x738585b473a4a3948432743243b182b194b0a960a940b24032402140742043107385908382534253a043703285b184b1a0b140b1b031432132402130a185ba84a05498b381b380b3b0834253843240514321324021402130) = box24044_2_gram5_run32 :=
  run_from_eq row24044Orientation.signs 32 12 0x738585b473a4a3948432743243b182b194b0a960a940b24032402140742043107385908382534253a043703285b184b1a0b140b1b031432132402130a185ba84a05498b381b380b3b0834253843240514321324021402130 box24044_2_gram5_run0_eq (box24044_2_gram5_run32_eq)

def box24044_2_gram5 : Tree 12 := .close 44 0x738585b473a4a3948432743243b182b194b0a960a940b24032402140742043107385908382534253a043703285b184b1a0b140b1b031432132402130a185ba84a05498b381b380b3b0834253843240514321324021402130
private theorem box24044_2_gram5_checked : box24044_2_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box24044_2_gram5_run (by decide +kernel)

private def box24044_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_2_gram4_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_2_gram6_run0 : Option (Grid 12) := box24044_2_gram6_run0Rows.map Grid.ofRows
private theorem box24044_2_gram6_run0_eq : (box24044_2_gram4_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_2_gram6_run0 := by decide +kernel

private theorem box24044_2_gram6_run : box24044_2_gram4_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_2_gram6_run0 :=
  box24044_2_gram6_run0_eq

def box24044_2_gram6 : Tree 12 := .close 1 0xb031
private theorem box24044_2_gram6_checked : box24044_2_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box24044_2_gram6_run (by decide +kernel)

def box24044_2_gram4 : Tree 12 := .split 36 0x8253425350b140514321324021402130b083425350b13240b354b08342534051432132402130b35450b1432132402130b08342533240b3544253432121303240b051432150212130 3 11 (-113052038938862) box24044_2_gram5 box24044_2_gram6
private theorem box24044_2_gram4_checked : box24044_2_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_2_gram4_run box24044_2_gram4_left_eq box24044_2_gram4_right_eq box24044_2_gram5_checked box24044_2_gram6_checked

def box24044_2_gram0 : Tree 12 := .split 14 0x80515021324021303210a3854385a875a39485b184b18451b0412140 3 11 (-131183010542741) box24044_2_gram1 box24044_2_gram4
private theorem box24044_2_gram0_checked : box24044_2_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_2_start = true :=
  Tree.checkToFrom_split_eq box24044_2_gram0_run box24044_2_gram0_left_eq box24044_2_gram0_right_eq box24044_2_gram1_checked box24044_2_gram4_checked

def box24044_2 : CoherenceTree 12 := .box box24044_2_gram0

theorem box24044_2_checked : box24044_2.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box24044_2_gram0)
    box24044_2_start_eq box24044_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

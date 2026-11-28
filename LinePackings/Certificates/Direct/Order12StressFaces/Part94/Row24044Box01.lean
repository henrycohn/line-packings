module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box24044_1_start : Option (Grid 12) := box24044_1_startRows.map Grid.ofRows
private theorem box24044_1_start_eq : (some (angleStart row24044Pattern row24044Cuts (205265626766245, 206004498580110))) = box24044_1_start := by decide +kernel

private def box24044_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_1_start.bind (run row24044Orientation.signs 32 0xb354825342534051432150213240214021304253405143215021324021304253324040514321502121303240425343213240213080514321502132402130321073854385a185a87585b184b18451b041214021303210))).map Grid.toRows)
private def box24044_1_gram0_run0 : Option (Grid 12) := box24044_1_gram0_run0Rows.map Grid.ofRows
private theorem box24044_1_gram0_run0_eq : (box24044_1_start.bind (run row24044Orientation.signs 32 0xb354825342534051432150213240214021304253405143215021324021304253324040514321502121303240425343213240213080514321502132402130321073854385a185a87585b184b18451b041214021303210)) = box24044_1_gram0_run0 := by decide +kernel

private def box24044_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_1_gram0_run0.bind (run row24044Orientation.signs 11 0xb3548253425340514321502132402140213042534051))).map Grid.toRows)
private def box24044_1_gram0_run32 : Option (Grid 12) := box24044_1_gram0_run32Rows.map Grid.ofRows
private theorem box24044_1_gram0_run32_eq : (box24044_1_gram0_run0.bind (run row24044Orientation.signs 11 0xb3548253425340514321502132402140213042534051)) = box24044_1_gram0_run32 := by decide +kernel

private theorem box24044_1_gram0_run : box24044_1_start.bind (run row24044Orientation.signs 43 0xb354825342534051432150213240214021304253405143215021324021304253324040514321502121303240425343213240213080514321502132402130321073854385a185a87585b184b18451b041214021303210) = box24044_1_gram0_run32 :=
  run_from_eq row24044Orientation.signs 32 11 0xb354825342534051432150213240214021304253405143215021324021304253324040514321502121303240425343213240213080514321502132402130321073854385a185a87585b184b18451b041214021303210 box24044_1_gram0_run0_eq (box24044_1_gram0_run32_eq)

private def box24044_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_1_gram0_run32 0 0 3 11 (-133983148891292) false).map Grid.toRows)
private def box24044_1_gram0_left : Option (Grid 12) := box24044_1_gram0_leftRows.map Grid.ofRows
private theorem box24044_1_gram0_left_eq : splitChild? row24044Orientation.signs box24044_1_gram0_run32 0 0 3 11 (-133983148891292) false = box24044_1_gram0_left := by decide +kernel

private def box24044_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_1_gram0_run32 0 0 3 11 (-133983148891292) true).map Grid.toRows)
private def box24044_1_gram0_right : Option (Grid 12) := box24044_1_gram0_rightRows.map Grid.ofRows
private theorem box24044_1_gram0_right_eq : splitChild? row24044Orientation.signs box24044_1_gram0_run32 0 0 3 11 (-133983148891292) true = box24044_1_gram0_right := by decide +kernel

private def box24044_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_1_gram0_left.bind (run row24044Orientation.signs 32 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3849395834253954392439043a042753250b14051a2415021924032402130a3b843b87385ba84b35498b3b08342532153753253b1405143215021324021402130))).map Grid.toRows)
private def box24044_1_gram1_run0 : Option (Grid 12) := box24044_1_gram1_run0Rows.map Grid.ofRows
private theorem box24044_1_gram1_run0_eq : (box24044_1_gram0_left.bind (run row24044Orientation.signs 32 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3849395834253954392439043a042753250b14051a2415021924032402130a3b843b87385ba84b35498b3b08342532153753253b1405143215021324021402130)) = box24044_1_gram1_run0 := by decide +kernel

private def box24044_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_1_gram1_run0.bind (run row24044Orientation.signs 16 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3))).map Grid.toRows)
private def box24044_1_gram1_run32 : Option (Grid 12) := box24044_1_gram1_run32Rows.map Grid.ofRows
private theorem box24044_1_gram1_run32_eq : (box24044_1_gram1_run0.bind (run row24044Orientation.signs 16 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3)) = box24044_1_gram1_run32 := by decide +kernel

private theorem box24044_1_gram1_run : box24044_1_gram0_left.bind (run row24044Orientation.signs 48 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3849395834253954392439043a042753250b14051a2415021924032402130a3b843b87385ba84b35498b3b08342532153753253b1405143215021324021402130) = box24044_1_gram1_run32 :=
  run_from_eq row24044Orientation.signs 32 16 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3849395834253954392439043a042753250b14051a2415021924032402130a3b843b87385ba84b35498b3b08342532153753253b1405143215021324021402130 box24044_1_gram1_run0_eq (box24044_1_gram1_run32_eq)

def box24044_1_gram1 : Tree 12 := .close 48 0x60a4a094a043a962a342a0b14051a24164903240a296a985a185a87585b498b3849395834253954392439043a042753250b14051a2415021924032402130a3b843b87385ba84b35498b3b08342532153753253b1405143215021324021402130
private theorem box24044_1_gram1_checked : box24044_1_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box24044_1_gram1_run (by decide +kernel)

private def box24044_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_1_gram0_right.bind (run row24044Orientation.signs 26 0xa875a8b4a5b4ba81ba60a8b4a1b4a094ba60a960a072a9627032a0b1b690a296ba84b08392439043a0428432a241432132402130))).map Grid.toRows)
private def box24044_1_gram2_run0 : Option (Grid 12) := box24044_1_gram2_run0Rows.map Grid.ofRows
private theorem box24044_1_gram2_run0_eq : (box24044_1_gram0_right.bind (run row24044Orientation.signs 26 0xa875a8b4a5b4ba81ba60a8b4a1b4a094ba60a960a072a9627032a0b1b690a296ba84b08392439043a0428432a241432132402130)) = box24044_1_gram2_run0 := by decide +kernel

private theorem box24044_1_gram2_run : box24044_1_gram0_right.bind (run row24044Orientation.signs 26 0xa875a8b4a5b4ba81ba60a8b4a1b4a094ba60a960a072a9627032a0b1b690a296ba84b08392439043a0428432a241432132402130) = box24044_1_gram2_run0 :=
  box24044_1_gram2_run0_eq

def box24044_1_gram2 : Tree 12 := .close 26 0xa875a8b4a5b4ba81ba60a8b4a1b4a094ba60a960a072a9627032a0b1b690a296ba84b08392439043a0428432a241432132402130
private theorem box24044_1_gram2_checked : box24044_1_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box24044_1_gram2_run (by decide +kernel)

def box24044_1_gram0 : Tree 12 := .split 43 0xb354825342534051432150213240214021304253405143215021324021304253324040514321502121303240425343213240213080514321502132402130321073854385a185a87585b184b18451b041214021303210 3 11 (-133983148891292) box24044_1_gram1 box24044_1_gram2
private theorem box24044_1_gram0_checked : box24044_1_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_1_start = true :=
  Tree.checkToFrom_split_eq box24044_1_gram0_run box24044_1_gram0_left_eq box24044_1_gram0_right_eq box24044_1_gram1_checked box24044_1_gram2_checked

def box24044_1 : CoherenceTree 12 := .box box24044_1_gram0

theorem box24044_1_checked : box24044_1.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box24044_1_gram0)
    box24044_1_start_eq box24044_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

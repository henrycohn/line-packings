module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box24044_4_start : Option (Grid 12) := box24044_4_startRows.map Grid.ofRows
private theorem box24044_4_start_eq : (some (angleStart row24044Pattern row24044Cuts (207482242207841, 207851678114774))) = box24044_4_start := by decide +kernel

private def box24044_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_start.bind (run row24044Orientation.signs 8 0x805150212130321085b18451b0412140))).map Grid.toRows)
private def box24044_4_gram0_run0 : Option (Grid 12) := box24044_4_gram0_run0Rows.map Grid.ofRows
private theorem box24044_4_gram0_run0_eq : (box24044_4_start.bind (run row24044Orientation.signs 8 0x805150212130321085b18451b0412140)) = box24044_4_gram0_run0 := by decide +kernel

private theorem box24044_4_gram0_run : box24044_4_start.bind (run row24044Orientation.signs 8 0x805150212130321085b18451b0412140) = box24044_4_gram0_run0 :=
  box24044_4_gram0_run0_eq

private def box24044_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram0_run0 0 0 3 11 (-127296303378300) false).map Grid.toRows)
private def box24044_4_gram0_left : Option (Grid 12) := box24044_4_gram0_leftRows.map Grid.ofRows
private theorem box24044_4_gram0_left_eq : splitChild? row24044Orientation.signs box24044_4_gram0_run0 0 0 3 11 (-127296303378300) false = box24044_4_gram0_left := by decide +kernel

private def box24044_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram0_run0 0 0 3 11 (-127296303378300) true).map Grid.toRows)
private def box24044_4_gram0_right : Option (Grid 12) := box24044_4_gram0_rightRows.map Grid.ofRows
private theorem box24044_4_gram0_right_eq : splitChild? row24044Orientation.signs box24044_4_gram0_run0 0 0 3 11 (-127296303378300) true = box24044_4_gram0_right := by decide +kernel

private def box24044_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram0_left.bind (run row24044Orientation.signs 32 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240213042532153405143215021324021304253215340514321502132402130425321534051432150213240213042532153405143213240215353b150b1b0314321))).map Grid.toRows)
private def box24044_4_gram1_run0 : Option (Grid 12) := box24044_4_gram1_run0Rows.map Grid.ofRows
private theorem box24044_4_gram1_run0_eq : (box24044_4_gram0_left.bind (run row24044Orientation.signs 32 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240213042532153405143215021324021304253215340514321502132402130425321534051432150213240213042532153405143213240215353b150b1b0314321)) = box24044_4_gram1_run0 := by decide +kernel

private def box24044_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram1_run0.bind (run row24044Orientation.signs 19 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240))).map Grid.toRows)
private def box24044_4_gram1_run32 : Option (Grid 12) := box24044_4_gram1_run32Rows.map Grid.ofRows
private theorem box24044_4_gram1_run32_eq : (box24044_4_gram1_run0.bind (run row24044Orientation.signs 19 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240)) = box24044_4_gram1_run32 := by decide +kernel

private theorem box24044_4_gram1_run : box24044_4_gram0_left.bind (run row24044Orientation.signs 51 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240213042532153405143215021324021304253215340514321502132402130425321534051432150213240213042532153405143213240215353b150b1b0314321) = box24044_4_gram1_run32 :=
  run_from_eq row24044Orientation.signs 32 19 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240213042532153405143215021324021304253215340514321502132402130425321534051432150213240213042532153405143213240215353b150b1b0314321 box24044_4_gram1_run0_eq (box24044_4_gram1_run32_eq)

private def box24044_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram1_run32 0 0 3 11 (-143243862874922) false).map Grid.toRows)
private def box24044_4_gram1_left : Option (Grid 12) := box24044_4_gram1_leftRows.map Grid.ofRows
private theorem box24044_4_gram1_left_eq : splitChild? row24044Orientation.signs box24044_4_gram1_run32 0 0 3 11 (-143243862874922) false = box24044_4_gram1_left := by decide +kernel

private def box24044_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram1_run32 0 0 3 11 (-143243862874922) true).map Grid.toRows)
private def box24044_4_gram1_right : Option (Grid 12) := box24044_4_gram1_rightRows.map Grid.ofRows
private theorem box24044_4_gram1_right_eq : splitChild? row24044Orientation.signs box24044_4_gram1_run32 0 0 3 11 (-143243862874922) true = box24044_4_gram1_right := by decide +kernel

private def box24044_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_4_gram2_run0 : Option (Grid 12) := box24044_4_gram2_run0Rows.map Grid.ofRows
private theorem box24044_4_gram2_run0_eq : (box24044_4_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_4_gram2_run0 := by decide +kernel

private theorem box24044_4_gram2_run : box24044_4_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_4_gram2_run0 :=
  box24044_4_gram2_run0_eq

def box24044_4_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_4_gram2_checked : box24044_4_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_4_gram2_run (by decide +kernel)

private def box24044_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram1_right.bind (run row24044Orientation.signs 32 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b4849390834253924395b184b150b140514321502194b092402130a375a05498b391b381b380b39183b0834253215395439043a37280b14051a2414321502194b032402130))).map Grid.toRows)
private def box24044_4_gram3_run0 : Option (Grid 12) := box24044_4_gram3_run0Rows.map Grid.ofRows
private theorem box24044_4_gram3_run0_eq : (box24044_4_gram1_right.bind (run row24044Orientation.signs 32 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b4849390834253924395b184b150b140514321502194b092402130a375a05498b391b381b380b39183b0834253215395439043a37280b14051a2414321502194b032402130)) = box24044_4_gram3_run0 := by decide +kernel

private def box24044_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram3_run0.bind (run row24044Orientation.signs 19 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b484939083))).map Grid.toRows)
private def box24044_4_gram3_run32 : Option (Grid 12) := box24044_4_gram3_run32Rows.map Grid.ofRows
private theorem box24044_4_gram3_run32_eq : (box24044_4_gram3_run0.bind (run row24044Orientation.signs 19 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b484939083)) = box24044_4_gram3_run32 := by decide +kernel

private theorem box24044_4_gram3_run : box24044_4_gram1_right.bind (run row24044Orientation.signs 51 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b4849390834253924395b184b150b140514321502194b092402130a375a05498b391b381b380b39183b0834253215395439043a37280b14051a2414321502194b032402130) = box24044_4_gram3_run32 :=
  run_from_eq row24044Orientation.signs 32 19 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b4849390834253924395b184b150b140514321502194b092402130a375a05498b391b381b380b39183b0834253215395439043a37280b14051a2414321502194b032402130 box24044_4_gram3_run0_eq (box24044_4_gram3_run32_eq)

def box24044_4_gram3 : Tree 12 := .close 51 0x60a4a094a043a372a962a3424051a24194b0649092403240a296a985a185a87585b4849390834253924395b184b150b140514321502194b092402130a375a05498b391b381b380b39183b0834253215395439043a37280b14051a2414321502194b032402130
private theorem box24044_4_gram3_checked : box24044_4_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box24044_4_gram3_run (by decide +kernel)

def box24044_4_gram1 : Tree 12 := .split 51 0x98b342539043b051405143215021324021307385a185a875b354425321534051432150213240213042532153405143215021324021304253215340514321502132402130425321534051432150213240213042532153405143213240215353b150b1b0314321 3 11 (-143243862874922) box24044_4_gram2 box24044_4_gram3
private theorem box24044_4_gram1_checked : box24044_4_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_4_gram1_run box24044_4_gram1_left_eq box24044_4_gram1_right_eq box24044_4_gram2_checked box24044_4_gram3_checked

private def box24044_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram0_right.bind (run row24044Orientation.signs 16 0xb08342537032432132402130b354425340515021324042534321213032404321))).map Grid.toRows)
private def box24044_4_gram4_run0 : Option (Grid 12) := box24044_4_gram4_run0Rows.map Grid.ofRows
private theorem box24044_4_gram4_run0_eq : (box24044_4_gram0_right.bind (run row24044Orientation.signs 16 0xb08342537032432132402130b354425340515021324042534321213032404321)) = box24044_4_gram4_run0 := by decide +kernel

private theorem box24044_4_gram4_run : box24044_4_gram0_right.bind (run row24044Orientation.signs 16 0xb08342537032432132402130b354425340515021324042534321213032404321) = box24044_4_gram4_run0 :=
  box24044_4_gram4_run0_eq

private def box24044_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram4_run0 0 0 3 11 (-110975441778696) false).map Grid.toRows)
private def box24044_4_gram4_left : Option (Grid 12) := box24044_4_gram4_leftRows.map Grid.ofRows
private theorem box24044_4_gram4_left_eq : splitChild? row24044Orientation.signs box24044_4_gram4_run0 0 0 3 11 (-110975441778696) false = box24044_4_gram4_left := by decide +kernel

private def box24044_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_4_gram4_run0 0 0 3 11 (-110975441778696) true).map Grid.toRows)
private def box24044_4_gram4_right : Option (Grid 12) := box24044_4_gram4_rightRows.map Grid.ofRows
private theorem box24044_4_gram4_right_eq : splitChild? row24044Orientation.signs box24044_4_gram4_run0 0 0 3 11 (-110975441778696) true = box24044_4_gram4_right := by decide +kernel

private def box24044_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram4_left.bind (run row24044Orientation.signs 32 0xa296a276a985a87585b476a48493954392437642743295b143b194b064b091b0b6906490a94092403240742043107385908384b180b140b1b03198b381b3b083a072))).map Grid.toRows)
private def box24044_4_gram5_run0 : Option (Grid 12) := box24044_4_gram5_run0Rows.map Grid.ofRows
private theorem box24044_4_gram5_run0_eq : (box24044_4_gram4_left.bind (run row24044Orientation.signs 32 0xa296a276a985a87585b476a48493954392437642743295b143b194b064b091b0b6906490a94092403240742043107385908384b180b140b1b03198b381b3b083a072)) = box24044_4_gram5_run0 := by decide +kernel

private def box24044_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram5_run0.bind (run row24044Orientation.signs 1 0xa296))).map Grid.toRows)
private def box24044_4_gram5_run32 : Option (Grid 12) := box24044_4_gram5_run32Rows.map Grid.ofRows
private theorem box24044_4_gram5_run32_eq : (box24044_4_gram5_run0.bind (run row24044Orientation.signs 1 0xa296)) = box24044_4_gram5_run32 := by decide +kernel

private theorem box24044_4_gram5_run : box24044_4_gram4_left.bind (run row24044Orientation.signs 33 0xa296a276a985a87585b476a48493954392437642743295b143b194b064b091b0b6906490a94092403240742043107385908384b180b140b1b03198b381b3b083a072) = box24044_4_gram5_run32 :=
  run_from_eq row24044Orientation.signs 32 1 0xa296a276a985a87585b476a48493954392437642743295b143b194b064b091b0b6906490a94092403240742043107385908384b180b140b1b03198b381b3b083a072 box24044_4_gram5_run0_eq (box24044_4_gram5_run32_eq)

def box24044_4_gram5 : Tree 12 := .close 33 0xa296a276a985a87585b476a48493954392437642743295b143b194b064b091b0b6906490a94092403240742043107385908384b180b140b1b03198b381b3b083a072
private theorem box24044_4_gram5_checked : box24044_4_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box24044_4_gram5_run (by decide +kernel)

private def box24044_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_4_gram4_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_4_gram6_run0 : Option (Grid 12) := box24044_4_gram6_run0Rows.map Grid.ofRows
private theorem box24044_4_gram6_run0_eq : (box24044_4_gram4_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_4_gram6_run0 := by decide +kernel

private theorem box24044_4_gram6_run : box24044_4_gram4_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_4_gram6_run0 :=
  box24044_4_gram6_run0_eq

def box24044_4_gram6 : Tree 12 := .close 1 0xb031
private theorem box24044_4_gram6_checked : box24044_4_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box24044_4_gram6_run (by decide +kernel)

def box24044_4_gram4 : Tree 12 := .split 16 0xb08342537032432132402130b354425340515021324042534321213032404321 3 11 (-110975441778696) box24044_4_gram5 box24044_4_gram6
private theorem box24044_4_gram4_checked : box24044_4_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_4_gram4_run box24044_4_gram4_left_eq box24044_4_gram4_right_eq box24044_4_gram5_checked box24044_4_gram6_checked

def box24044_4_gram0 : Tree 12 := .split 8 0x805150212130321085b18451b0412140 3 11 (-127296303378300) box24044_4_gram1 box24044_4_gram4
private theorem box24044_4_gram0_checked : box24044_4_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_4_start = true :=
  Tree.checkToFrom_split_eq box24044_4_gram0_run box24044_4_gram0_left_eq box24044_4_gram0_right_eq box24044_4_gram1_checked box24044_4_gram4_checked

def box24044_4 : CoherenceTree 12 := .box box24044_4_gram0

theorem box24044_4_checked : box24044_4.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box24044_4_gram0)
    box24044_4_start_eq box24044_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

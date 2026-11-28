module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box24044_3_start : Option (Grid 12) := box24044_3_startRows.map Grid.ofRows
private theorem box24044_3_start_eq : (some (angleStart row24044Pattern row24044Cuts (206743370393976, 207482242207841))) = box24044_3_start := by decide +kernel

private def box24044_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_start.bind (run row24044Orientation.signs 9 0x8051502121303210a87584b18451b0412140))).map Grid.toRows)
private def box24044_3_gram0_run0 : Option (Grid 12) := box24044_3_gram0_run0Rows.map Grid.ofRows
private theorem box24044_3_gram0_run0_eq : (box24044_3_start.bind (run row24044Orientation.signs 9 0x8051502121303210a87584b18451b0412140)) = box24044_3_gram0_run0 := by decide +kernel

private theorem box24044_3_gram0_run : box24044_3_start.bind (run row24044Orientation.signs 9 0x8051502121303210a87584b18451b0412140) = box24044_3_gram0_run0 :=
  box24044_3_gram0_run0_eq

private def box24044_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram0_run0 0 0 3 11 (-128353557042121) false).map Grid.toRows)
private def box24044_3_gram0_left : Option (Grid 12) := box24044_3_gram0_leftRows.map Grid.ofRows
private theorem box24044_3_gram0_left_eq : splitChild? row24044Orientation.signs box24044_3_gram0_run0 0 0 3 11 (-128353557042121) false = box24044_3_gram0_left := by decide +kernel

private def box24044_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram0_run0 0 0 3 11 (-128353557042121) true).map Grid.toRows)
private def box24044_3_gram0_right : Option (Grid 12) := box24044_3_gram0_rightRows.map Grid.ofRows
private theorem box24044_3_gram0_right_eq : splitChild? row24044Orientation.signs box24044_3_gram0_run0 0 0 3 11 (-128353557042121) true = box24044_3_gram0_right := by decide +kernel

private def box24044_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram0_left.bind (run row24044Orientation.signs 32 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b354425321534051432150213240213042532153405143215021324021304253405143215021324021304253215340514321502132402130425321533240425343212130324053b1b0314321))).map Grid.toRows)
private def box24044_3_gram1_run0 : Option (Grid 12) := box24044_3_gram1_run0Rows.map Grid.ofRows
private theorem box24044_3_gram1_run0_eq : (box24044_3_gram0_left.bind (run row24044Orientation.signs 32 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b354425321534051432150213240213042532153405143215021324021304253405143215021324021304253215340514321502132402130425321533240425343212130324053b1b0314321)) = box24044_3_gram1_run0 := by decide +kernel

private def box24044_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram1_run0.bind (run row24044Orientation.signs 27 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b35442532153405143215021))).map Grid.toRows)
private def box24044_3_gram1_run32 : Option (Grid 12) := box24044_3_gram1_run32Rows.map Grid.ofRows
private theorem box24044_3_gram1_run32_eq : (box24044_3_gram1_run0.bind (run row24044Orientation.signs 27 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b35442532153405143215021)) = box24044_3_gram1_run32 := by decide +kernel

private theorem box24044_3_gram1_run : box24044_3_gram0_left.bind (run row24044Orientation.signs 59 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b354425321534051432150213240213042532153405143215021324021304253405143215021324021304253215340514321502132402130425321533240425343212130324053b1b0314321) = box24044_3_gram1_run32 :=
  run_from_eq row24044Orientation.signs 32 27 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b354425321534051432150213240213042532153405143215021324021304253405143215021324021304253215340514321502132402130425321533240425343212130324053b1b0314321 box24044_3_gram1_run0_eq (box24044_3_gram1_run32_eq)

private def box24044_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram1_run32 0 0 3 11 (-146677954766756) false).map Grid.toRows)
private def box24044_3_gram1_left : Option (Grid 12) := box24044_3_gram1_leftRows.map Grid.ofRows
private theorem box24044_3_gram1_left_eq : splitChild? row24044Orientation.signs box24044_3_gram1_run32 0 0 3 11 (-146677954766756) false = box24044_3_gram1_left := by decide +kernel

private def box24044_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram1_run32 0 0 3 11 (-146677954766756) true).map Grid.toRows)
private def box24044_3_gram1_right : Option (Grid 12) := box24044_3_gram1_rightRows.map Grid.ofRows
private theorem box24044_3_gram1_right_eq : splitChild? row24044Orientation.signs box24044_3_gram1_run32 0 0 3 11 (-146677954766756) true = box24044_3_gram1_right := by decide +kernel

private def box24044_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_3_gram2_run0 : Option (Grid 12) := box24044_3_gram2_run0Rows.map Grid.ofRows
private theorem box24044_3_gram2_run0_eq : (box24044_3_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_3_gram2_run0 := by decide +kernel

private theorem box24044_3_gram2_run : box24044_3_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_3_gram2_run0 :=
  box24044_3_gram2_run0_eq

def box24044_3_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_3_gram2_checked : box24044_3_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_3_gram2_run (by decide +kernel)

private def box24044_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram1_right.bind (run row24044Orientation.signs 32 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185a87585b4ba84a054849381939583918390834253215350b140514321502192403240213098b391b380b3b083425321539543b24380b140514321502132402130))).map Grid.toRows)
private def box24044_3_gram3_run0 : Option (Grid 12) := box24044_3_gram3_run0Rows.map Grid.ofRows
private theorem box24044_3_gram3_run0_eq : (box24044_3_gram1_right.bind (run row24044Orientation.signs 32 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185a87585b4ba84a054849381939583918390834253215350b140514321502192403240213098b391b380b3b083425321539543b24380b140514321502132402130)) = box24044_3_gram3_run0 := by decide +kernel

private def box24044_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram3_run0.bind (run row24044Orientation.signs 32 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185))).map Grid.toRows)
private def box24044_3_gram3_run32 : Option (Grid 12) := box24044_3_gram3_run32Rows.map Grid.ofRows
private theorem box24044_3_gram3_run32_eq : (box24044_3_gram3_run0.bind (run row24044Orientation.signs 32 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185)) = box24044_3_gram3_run32 := by decide +kernel

private def box24044_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram3_run32.bind (run row24044Orientation.signs 21 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942))).map Grid.toRows)
private def box24044_3_gram3_run64 : Option (Grid 12) := box24044_3_gram3_run64Rows.map Grid.ofRows
private theorem box24044_3_gram3_run64_eq : (box24044_3_gram3_run32.bind (run row24044Orientation.signs 21 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942)) = box24044_3_gram3_run64 := by decide +kernel

private theorem box24044_3_gram3_run : box24044_3_gram1_right.bind (run row24044Orientation.signs 85 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185a87585b4ba84a054849381939583918390834253215350b140514321502192403240213098b391b380b3b083425321539543b24380b140514321502132402130) = box24044_3_gram3_run64 :=
  run_from_eq row24044Orientation.signs 32 53 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185a87585b4ba84a054849381939583918390834253215350b140514321502192403240213098b391b380b3b083425321539543b24380b140514321502132402130 box24044_3_gram3_run0_eq (run_from_eq row24044Orientation.signs 32 21 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185 box24044_3_gram3_run32_eq (box24044_3_gram3_run64_eq))

def box24044_3_gram3 : Tree 12 := .close 85 0xa962a942a241a1b0ba60ba409240213094a692a6a296a096a2b5a1b4a0b4ba8442532153a072a962a942b251a241432194b06490ba60924032402130a296a985a185a87585b442532153a072703295b184b1a0b14051a241432194b0b690924032402130a296a985a185a87585b4ba84a054849381939583918390834253215350b140514321502192403240213098b391b380b3b083425321539543b24380b140514321502132402130
private theorem box24044_3_gram3_checked : box24044_3_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box24044_3_gram3_run (by decide +kernel)

def box24044_3_gram1 : Tree 12 := .split 59 0x4253215340514321502132402130b0834253215340514321502132402130425340514321502132402130b354425321534051432150213240213042532153405143215021324021304253405143215021324021304253215340514321502132402130425321533240425343212130324053b1b0314321 3 11 (-146677954766756) box24044_3_gram2 box24044_3_gram3
private theorem box24044_3_gram1_checked : box24044_3_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_3_gram1_run box24044_3_gram1_left_eq box24044_3_gram1_right_eq box24044_3_gram2_checked box24044_3_gram3_checked

private def box24044_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram0_right.bind (run row24044Orientation.signs 32 0x425350b140514321324021402130b083425350b14051432132402130b354b08350b1432132402130b354b08342534051432132402130b354425350b1432132402130b08342533240b35442534321213032404321))).map Grid.toRows)
private def box24044_3_gram4_run0 : Option (Grid 12) := box24044_3_gram4_run0Rows.map Grid.ofRows
private theorem box24044_3_gram4_run0_eq : (box24044_3_gram0_right.bind (run row24044Orientation.signs 32 0x425350b140514321324021402130b083425350b14051432132402130b354b08350b1432132402130b354b08342534051432132402130b354425350b1432132402130b08342533240b35442534321213032404321)) = box24044_3_gram4_run0 := by decide +kernel

private def box24044_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram4_run0.bind (run row24044Orientation.signs 10 0x425350b140514321324021402130b083425350b1))).map Grid.toRows)
private def box24044_3_gram4_run32 : Option (Grid 12) := box24044_3_gram4_run32Rows.map Grid.ofRows
private theorem box24044_3_gram4_run32_eq : (box24044_3_gram4_run0.bind (run row24044Orientation.signs 10 0x425350b140514321324021402130b083425350b1)) = box24044_3_gram4_run32 := by decide +kernel

private theorem box24044_3_gram4_run : box24044_3_gram0_right.bind (run row24044Orientation.signs 42 0x425350b140514321324021402130b083425350b14051432132402130b354b08350b1432132402130b354b08342534051432132402130b354425350b1432132402130b08342533240b35442534321213032404321) = box24044_3_gram4_run32 :=
  run_from_eq row24044Orientation.signs 32 10 0x425350b140514321324021402130b083425350b14051432132402130b354b08350b1432132402130b354b08342534051432132402130b354425350b1432132402130b08342533240b35442534321213032404321 box24044_3_gram4_run0_eq (box24044_3_gram4_run32_eq)

private def box24044_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram4_run32 0 0 3 11 (-110008567161012) false).map Grid.toRows)
private def box24044_3_gram4_left : Option (Grid 12) := box24044_3_gram4_leftRows.map Grid.ofRows
private theorem box24044_3_gram4_left_eq : splitChild? row24044Orientation.signs box24044_3_gram4_run32 0 0 3 11 (-110008567161012) false = box24044_3_gram4_left := by decide +kernel

private def box24044_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_3_gram4_run32 0 0 3 11 (-110008567161012) true).map Grid.toRows)
private def box24044_3_gram4_right : Option (Grid 12) := box24044_3_gram4_rightRows.map Grid.ofRows
private theorem box24044_3_gram4_right_eq : splitChild? row24044Orientation.signs box24044_3_gram4_run32 0 0 3 11 (-110008567161012) true = box24044_3_gram4_right := by decide +kernel

private def box24044_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram4_left.bind (run row24044Orientation.signs 32 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a94092403240742043107385a875908342539143703285b1a0b180b140b1b0314321324021402130a185ba84a05498b381b3b0834253843240514321324021402130))).map Grid.toRows)
private def box24044_3_gram5_run0 : Option (Grid 12) := box24044_3_gram5_run0Rows.map Grid.ofRows
private theorem box24044_3_gram5_run0_eq : (box24044_3_gram4_left.bind (run row24044Orientation.signs 32 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a94092403240742043107385a875908342539143703285b1a0b180b140b1b0314321324021402130a185ba84a05498b381b3b0834253843240514321324021402130)) = box24044_3_gram5_run0 := by decide +kernel

private def box24044_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram5_run0.bind (run row24044Orientation.signs 15 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a940))).map Grid.toRows)
private def box24044_3_gram5_run32 : Option (Grid 12) := box24044_3_gram5_run32Rows.map Grid.ofRows
private theorem box24044_3_gram5_run32_eq : (box24044_3_gram5_run0.bind (run row24044Orientation.signs 15 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a940)) = box24044_3_gram5_run32 := by decide +kernel

private theorem box24044_3_gram5_run : box24044_3_gram4_left.bind (run row24044Orientation.signs 47 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a94092403240742043107385a875908342539143703285b1a0b180b140b1b0314321324021402130a185ba84a05498b381b3b0834253843240514321324021402130) = box24044_3_gram5_run32 :=
  run_from_eq row24044Orientation.signs 32 15 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a94092403240742043107385a875908342539143703285b1a0b180b140b1b0314321324021402130a185ba84a05498b381b3b0834253843240514321324021402130 box24044_3_gram5_run0_eq (box24044_3_gram5_run32_eq)

def box24044_3_gram5 : Tree 12 := .close 47 0x72a6a296a98576a495439243743295b143b194b064b091b0b6906490a94092403240742043107385a875908342539143703285b1a0b180b140b1b0314321324021402130a185ba84a05498b381b3b0834253843240514321324021402130
private theorem box24044_3_gram5_checked : box24044_3_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box24044_3_gram5_run (by decide +kernel)

private def box24044_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_3_gram4_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_3_gram6_run0 : Option (Grid 12) := box24044_3_gram6_run0Rows.map Grid.ofRows
private theorem box24044_3_gram6_run0_eq : (box24044_3_gram4_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_3_gram6_run0 := by decide +kernel

private theorem box24044_3_gram6_run : box24044_3_gram4_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_3_gram6_run0 :=
  box24044_3_gram6_run0_eq

def box24044_3_gram6 : Tree 12 := .close 1 0xb031
private theorem box24044_3_gram6_checked : box24044_3_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box24044_3_gram6_run (by decide +kernel)

def box24044_3_gram4 : Tree 12 := .split 42 0x425350b140514321324021402130b083425350b14051432132402130b354b08350b1432132402130b354b08342534051432132402130b354425350b1432132402130b08342533240b35442534321213032404321 3 11 (-110008567161012) box24044_3_gram5 box24044_3_gram6
private theorem box24044_3_gram4_checked : box24044_3_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_3_gram4_run box24044_3_gram4_left_eq box24044_3_gram4_right_eq box24044_3_gram5_checked box24044_3_gram6_checked

def box24044_3_gram0 : Tree 12 := .split 9 0x8051502121303210a87584b18451b0412140 3 11 (-128353557042121) box24044_3_gram1 box24044_3_gram4
private theorem box24044_3_gram0_checked : box24044_3_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_3_start = true :=
  Tree.checkToFrom_split_eq box24044_3_gram0_run box24044_3_gram0_left_eq box24044_3_gram0_right_eq box24044_3_gram1_checked box24044_3_gram4_checked

def box24044_3 : CoherenceTree 12 := .box box24044_3_gram0

theorem box24044_3_checked : box24044_3.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box24044_3_gram0)
    box24044_3_start_eq box24044_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

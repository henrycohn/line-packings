module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28709 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28709_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28709Pattern row28709Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28709_5_start : Option (Grid 12) := box28709_5_startRows.map Grid.ofRows
private theorem box28709_5_start_eq : (some (angleStart row28709Pattern row28709Cuts (208590549928640, 208959985835573))) = box28709_5_start := by decide +kernel

private def box28709_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_start.bind (run row28709Orientation.signs 16 0x43a9b0a8b398649782976197b093409194a097b8b9a8b784b9a38491409194a0))).map Grid.toRows)
private def box28709_5_gram0_run0 : Option (Grid 12) := box28709_5_gram0_run0Rows.map Grid.ofRows
private theorem box28709_5_gram0_run0_eq : (box28709_5_start.bind (run row28709Orientation.signs 16 0x43a9b0a8b398649782976197b093409194a097b8b9a8b784b9a38491409194a0)) = box28709_5_gram0_run0 := by decide +kernel

private theorem box28709_5_gram0_run : box28709_5_start.bind (run row28709Orientation.signs 16 0x43a9b0a8b398649782976197b093409194a097b8b9a8b784b9a38491409194a0) = box28709_5_gram0_run0 :=
  box28709_5_gram0_run0_eq

private def box28709_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_5_gram0_run0 0 0 1 10 (169919215746124) false).map Grid.toRows)
private def box28709_5_gram0_left : Option (Grid 12) := box28709_5_gram0_leftRows.map Grid.ofRows
private theorem box28709_5_gram0_left_eq : splitChild? row28709Orientation.signs box28709_5_gram0_run0 0 0 1 10 (169919215746124) false = box28709_5_gram0_left := by decide +kernel

private def box28709_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_5_gram0_run0 0 0 1 10 (169919215746124) true).map Grid.toRows)
private def box28709_5_gram0_right : Option (Grid 12) := box28709_5_gram0_rightRows.map Grid.ofRows
private theorem box28709_5_gram0_right_eq : splitChild? row28709Orientation.signs box28709_5_gram0_run0 0 0 1 10 (169919215746124) true = box28709_5_gram0_right := by decide +kernel

private def box28709_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram0_left.bind (run row28709Orientation.signs 32 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba40762073a943a997b8b9a8b0a8b287a794719470946094b78484a391a381a39083a143904384916491439140918271803194a0ba40b0a891a381a380a3b04343a1a031))).map Grid.toRows)
private def box28709_5_gram1_run0 : Option (Grid 12) := box28709_5_gram1_run0Rows.map Grid.ofRows
private theorem box28709_5_gram1_run0_eq : (box28709_5_gram0_left.bind (run row28709Orientation.signs 32 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba40762073a943a997b8b9a8b0a8b287a794719470946094b78484a391a381a39083a143904384916491439140918271803194a0ba40b0a891a381a380a3b04343a1a031)) = box28709_5_gram1_run0 := by decide +kernel

private def box28709_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram1_run0.bind (run row28709Orientation.signs 32 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba407620))).map Grid.toRows)
private def box28709_5_gram1_run32 : Option (Grid 12) := box28709_5_gram1_run32Rows.map Grid.ofRows
private theorem box28709_5_gram1_run32_eq : (box28709_5_gram1_run0.bind (run row28709Orientation.signs 32 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba407620)) = box28709_5_gram1_run32 := by decide +kernel

private def box28709_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram1_run32.bind (run row28709Orientation.signs 14 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653))).map Grid.toRows)
private def box28709_5_gram1_run64 : Option (Grid 12) := box28709_5_gram1_run64Rows.map Grid.ofRows
private theorem box28709_5_gram1_run64_eq : (box28709_5_gram1_run32.bind (run row28709Orientation.signs 14 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653)) = box28709_5_gram1_run64 := by decide +kernel

private theorem box28709_5_gram1_run : box28709_5_gram0_left.bind (run row28709Orientation.signs 78 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba40762073a943a997b8b9a8b0a8b287a794719470946094b78484a391a381a39083a143904384916491439140918271803194a0ba40b0a891a381a380a3b04343a1a031) = box28709_5_gram1_run64 :=
  run_from_eq row28709Orientation.signs 32 46 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba40762073a943a997b8b9a8b0a8b287a794719470946094b78484a391a381a39083a143904384916491439140918271803194a0ba40b0a891a381a380a3b04343a1a031 box28709_5_gram1_run0_eq (run_from_eq row28709Orientation.signs 32 14 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba407620 box28709_5_gram1_run32_eq (box28709_5_gram1_run64_eq))

def box28709_5_gram1 : Tree 12 := .close 78 0x70627691709160a9a6976175a7947194a6b375b391a390837563b653a14390437632439175817381a031803132b094a043a997b8b9a8b0a8b3987394719481a39083b273a143b04390437391a0318031403132b094a03270ba40762073a943a997b8b9a8b0a8b287a794719470946094b78484a391a381a39083a143904384916491439140918271803194a0ba40b0a891a381a380a3b04343a1a031
private theorem box28709_5_gram1_checked : box28709_5_gram1.checkToFrom row28709Orientation.signs (fun _ => false) box28709_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box28709_5_gram1_run (by decide +kernel)

private def box28709_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram0_right.bind (run row28709Orientation.signs 32 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8b398b198ba40b051b9a8b198b0435043543194a0ba4043a9b9a8b0a854b3b043409194a0ba4043a99083b043439140919031803194a0b0a891a381a380a3a031))).map Grid.toRows)
private def box28709_5_gram2_run0 : Option (Grid 12) := box28709_5_gram2_run0Rows.map Grid.ofRows
private theorem box28709_5_gram2_run0_eq : (box28709_5_gram0_right.bind (run row28709Orientation.signs 32 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8b398b198ba40b051b9a8b198b0435043543194a0ba4043a9b9a8b0a854b3b043409194a0ba4043a99083b043439140919031803194a0b0a891a381a380a3a031)) = box28709_5_gram2_run0 := by decide +kernel

private def box28709_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram2_run0.bind (run row28709Orientation.signs 11 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8))).map Grid.toRows)
private def box28709_5_gram2_run32 : Option (Grid 12) := box28709_5_gram2_run32Rows.map Grid.ofRows
private theorem box28709_5_gram2_run32_eq : (box28709_5_gram2_run0.bind (run row28709Orientation.signs 11 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8)) = box28709_5_gram2_run32 := by decide +kernel

private theorem box28709_5_gram2_run : box28709_5_gram0_right.bind (run row28709Orientation.signs 43 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8b398b198ba40b051b9a8b198b0435043543194a0ba4043a9b9a8b0a854b3b043409194a0ba4043a99083b043439140919031803194a0b0a891a381a380a3a031) = box28709_5_gram2_run32 :=
  run_from_eq row28709Orientation.signs 32 11 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8b398b198ba40b051b9a8b198b0435043543194a0ba4043a9b9a8b0a854b3b043409194a0ba4043a99083b043439140919031803194a0b0a891a381a380a3a031 box28709_5_gram2_run0_eq (box28709_5_gram2_run32_eq)

private def box28709_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_5_gram2_run32 0 0 1 10 (189439600790848) false).map Grid.toRows)
private def box28709_5_gram2_left : Option (Grid 12) := box28709_5_gram2_leftRows.map Grid.ofRows
private theorem box28709_5_gram2_left_eq : splitChild? row28709Orientation.signs box28709_5_gram2_run32 0 0 1 10 (189439600790848) false = box28709_5_gram2_left := by decide +kernel

private def box28709_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28709Orientation.signs box28709_5_gram2_run32 0 0 1 10 (189439600790848) true).map Grid.toRows)
private def box28709_5_gram2_right : Option (Grid 12) := box28709_5_gram2_rightRows.map Grid.ofRows
private theorem box28709_5_gram2_right_eq : splitChild? row28709Orientation.signs box28709_5_gram2_run32 0 0 1 10 (189439600790848) true = box28709_5_gram2_right := by decide +kernel

private def box28709_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram2_left.bind (run row28709Orientation.signs 32 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0ba40762043a9b398b19871947094609464b39083b653607254b164914391709140919031803194a097b8b9a8b398b19861b5719491a381a380a3b653a031ba40))).map Grid.toRows)
private def box28709_5_gram3_run0 : Option (Grid 12) := box28709_5_gram3_run0Rows.map Grid.ofRows
private theorem box28709_5_gram3_run0_eq : (box28709_5_gram2_left.bind (run row28709Orientation.signs 32 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0ba40762043a9b398b19871947094609464b39083b653607254b164914391709140919031803194a097b8b9a8b398b19861b5719491a381a380a3b653a031ba40)) = box28709_5_gram3_run0 := by decide +kernel

private def box28709_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram3_run0.bind (run row28709Orientation.signs 15 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0))).map Grid.toRows)
private def box28709_5_gram3_run32 : Option (Grid 12) := box28709_5_gram3_run32Rows.map Grid.ofRows
private theorem box28709_5_gram3_run32_eq : (box28709_5_gram3_run0.bind (run row28709Orientation.signs 15 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0)) = box28709_5_gram3_run32 := by decide +kernel

private theorem box28709_5_gram3_run : box28709_5_gram2_left.bind (run row28709Orientation.signs 47 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0ba40762043a9b398b19871947094609464b39083b653607254b164914391709140919031803194a097b8b9a8b398b19861b5719491a381a380a3b653a031ba40) = box28709_5_gram3_run32 :=
  run_from_eq row28709Orientation.signs 32 15 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0ba40762043a9b398b19871947094609464b39083b653607254b164914391709140919031803194a097b8b9a8b398b19861b5719491a381a380a3b653a031ba40 box28709_5_gram3_run0_eq (box28709_5_gram3_run32_eq)

def box28709_5_gram3 : Tree 12 := .close 47 0x70627691978160a9a69761b5a79471947094a6b3b65340919781534194a0ba40762043a9b398b19871947094609464b39083b653607254b164914391709140919031803194a097b8b9a8b398b19861b5719491a381a380a3b653a031ba40
private theorem box28709_5_gram3_checked : box28709_5_gram3.checkToFrom row28709Orientation.signs (fun _ => false) box28709_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box28709_5_gram3_run (by decide +kernel)

private def box28709_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28709_5_gram2_right.bind (run row28709Orientation.signs 15 0x706276947094609464b3908364914391409194a091a390a380a3b653a031))).map Grid.toRows)
private def box28709_5_gram4_run0 : Option (Grid 12) := box28709_5_gram4_run0Rows.map Grid.ofRows
private theorem box28709_5_gram4_run0_eq : (box28709_5_gram2_right.bind (run row28709Orientation.signs 15 0x706276947094609464b3908364914391409194a091a390a380a3b653a031)) = box28709_5_gram4_run0 := by decide +kernel

private theorem box28709_5_gram4_run : box28709_5_gram2_right.bind (run row28709Orientation.signs 15 0x706276947094609464b3908364914391409194a091a390a380a3b653a031) = box28709_5_gram4_run0 :=
  box28709_5_gram4_run0_eq

def box28709_5_gram4 : Tree 12 := .close 15 0x706276947094609464b3908364914391409194a091a390a380a3b653a031
private theorem box28709_5_gram4_checked : box28709_5_gram4.checkToFrom row28709Orientation.signs (fun _ => false) box28709_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box28709_5_gram4_run (by decide +kernel)

def box28709_5_gram2 : Tree 12 := .split 43 0x97b8b9a8b043b051ba40b398b198b794b043b051b9a8b398b198ba40b051b9a8b198b0435043543194a0ba4043a9b9a8b0a854b3b043409194a0ba4043a99083b043439140919031803194a0b0a891a381a380a3a031 1 10 (189439600790848) box28709_5_gram3 box28709_5_gram4
private theorem box28709_5_gram2_checked : box28709_5_gram2.checkToFrom row28709Orientation.signs (fun _ => false) box28709_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box28709_5_gram2_run box28709_5_gram2_left_eq box28709_5_gram2_right_eq box28709_5_gram3_checked box28709_5_gram4_checked

def box28709_5_gram0 : Tree 12 := .split 16 0x43a9b0a8b398649782976197b093409194a097b8b9a8b784b9a38491409194a0 1 10 (169919215746124) box28709_5_gram1 box28709_5_gram2
private theorem box28709_5_gram0_checked : box28709_5_gram0.checkToFrom row28709Orientation.signs (fun _ => false) box28709_5_start = true :=
  Tree.checkToFrom_split_eq box28709_5_gram0_run box28709_5_gram0_left_eq box28709_5_gram0_right_eq box28709_5_gram1_checked box28709_5_gram2_checked

def box28709_5 : CoherenceTree 12 := .box box28709_5_gram0

theorem box28709_5_checked : box28709_5.withAngles row28709Pattern row28709Orientation.signs row28709Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28709Pattern) (s := row28709Orientation.signs) (cuts := row28709Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28709_5_gram0)
    box28709_5_start_eq box28709_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

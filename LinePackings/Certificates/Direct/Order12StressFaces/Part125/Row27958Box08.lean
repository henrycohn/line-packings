module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27958_8_start : Option (Grid 12) := box27958_8_startRows.map Grid.ofRows
private theorem box27958_8_start_eq : (some (angleStart row27958Pattern row27958Cuts (208959985835573, 209329421742506))) = box27958_8_start := by decide +kernel

private def box27958_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_start.bind (run row27958Orientation.signs 4 0x3210215073518541))).map Grid.toRows)
private def box27958_8_gram0_run0 : Option (Grid 12) := box27958_8_gram0_run0Rows.map Grid.ofRows
private theorem box27958_8_gram0_run0_eq : (box27958_8_start.bind (run row27958Orientation.signs 4 0x3210215073518541)) = box27958_8_gram0_run0 := by decide +kernel

private theorem box27958_8_gram0_run : box27958_8_start.bind (run row27958Orientation.signs 4 0x3210215073518541) = box27958_8_gram0_run0 :=
  box27958_8_gram0_run0_eq

private def box27958_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram0_run0 0 0 3 7 (103955659412766) false).map Grid.toRows)
private def box27958_8_gram0_left : Option (Grid 12) := box27958_8_gram0_leftRows.map Grid.ofRows
private theorem box27958_8_gram0_left_eq : splitChild? row27958Orientation.signs box27958_8_gram0_run0 0 0 3 7 (103955659412766) false = box27958_8_gram0_left := by decide +kernel

private def box27958_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram0_run0 0 0 3 7 (103955659412766) true).map Grid.toRows)
private def box27958_8_gram0_right : Option (Grid 12) := box27958_8_gram0_rightRows.map Grid.ofRows
private theorem box27958_8_gram0_right_eq : splitChild? row27958Orientation.signs box27958_8_gram0_run0 0 0 3 7 (103955659412766) true = box27958_8_gram0_right := by decide +kernel

private theorem box27958_8_gram1_run : box27958_8_gram0_left.bind (run row27958Orientation.signs 0 0x0) = box27958_8_gram0_left :=
  run_from_zero row27958Orientation.signs 0 box27958_8_gram0_left

private def box27958_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram0_left 0 0 3 7 (68336589121720) false).map Grid.toRows)
private def box27958_8_gram1_left : Option (Grid 12) := box27958_8_gram1_leftRows.map Grid.ofRows
private theorem box27958_8_gram1_left_eq : splitChild? row27958Orientation.signs box27958_8_gram0_left 0 0 3 7 (68336589121720) false = box27958_8_gram1_left := by decide +kernel

private def box27958_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram0_left 0 0 3 7 (68336589121720) true).map Grid.toRows)
private def box27958_8_gram1_right : Option (Grid 12) := box27958_8_gram1_rightRows.map Grid.ofRows
private theorem box27958_8_gram1_right_eq : splitChild? row27958Orientation.signs box27958_8_gram0_left 0 0 3 7 (68336589121720) true = box27958_8_gram1_right := by decide +kernel

private def box27958_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27958_8_gram2_run0 : Option (Grid 12) := box27958_8_gram2_run0Rows.map Grid.ofRows
private theorem box27958_8_gram2_run0_eq : (box27958_8_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371)) = box27958_8_gram2_run0 := by decide +kernel

private theorem box27958_8_gram2_run : box27958_8_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371) = box27958_8_gram2_run0 :=
  box27958_8_gram2_run0_eq

def box27958_8_gram2 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27958_8_gram2_checked : box27958_8_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_8_gram2_run (by decide +kernel)

private def box27958_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram1_right.bind (run row27958Orientation.signs 32 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b85287857181939175b75395719271827153412130321095b89573917390739143b781857143719540213095b894b8437597839283b97382738173b7535371327150717031))).map Grid.toRows)
private def box27958_8_gram3_run0 : Option (Grid 12) := box27958_8_gram3_run0Rows.map Grid.ofRows
private theorem box27958_8_gram3_run0_eq : (box27958_8_gram1_right.bind (run row27958Orientation.signs 32 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b85287857181939175b75395719271827153412130321095b89573917390739143b781857143719540213095b894b8437597839283b97382738173b7535371327150717031)) = box27958_8_gram3_run0 := by decide +kernel

private def box27958_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram3_run0.bind (run row27958Orientation.signs 27 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b852878571))).map Grid.toRows)
private def box27958_8_gram3_run32 : Option (Grid 12) := box27958_8_gram3_run32Rows.map Grid.ofRows
private theorem box27958_8_gram3_run32_eq : (box27958_8_gram3_run0.bind (run row27958Orientation.signs 27 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b852878571)) = box27958_8_gram3_run32 := by decide +kernel

private theorem box27958_8_gram3_run : box27958_8_gram1_right.bind (run row27958Orientation.signs 59 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b85287857181939175b75395719271827153412130321095b89573917390739143b781857143719540213095b894b8437597839283b97382738173b7535371327150717031) = box27958_8_gram3_run32 :=
  run_from_eq row27958Orientation.signs 32 27 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b85287857181939175b75395719271827153412130321095b89573917390739143b781857143719540213095b894b8437597839283b97382738173b7535371327150717031 box27958_8_gram3_run0_eq (box27958_8_gram3_run32_eq)

private def box27958_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram3_run32 0 0 3 7 (86146124267243) false).map Grid.toRows)
private def box27958_8_gram3_left : Option (Grid 12) := box27958_8_gram3_leftRows.map Grid.ofRows
private theorem box27958_8_gram3_left_eq : splitChild? row27958Orientation.signs box27958_8_gram3_run32 0 0 3 7 (86146124267243) false = box27958_8_gram3_left := by decide +kernel

private def box27958_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_8_gram3_run32 0 0 3 7 (86146124267243) true).map Grid.toRows)
private def box27958_8_gram3_right : Option (Grid 12) := box27958_8_gram3_rightRows.map Grid.ofRows
private theorem box27958_8_gram3_right_eq : splitChild? row27958Orientation.signs box27958_8_gram3_run32 0 0 3 7 (86146124267243) true = box27958_8_gram3_right := by decide +kernel

private def box27958_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram3_left.bind (run row27958Orientation.signs 32 0xa274a754a593a753a543a352a29153714371927152714271423121909270327097b895b873b885b792a5b9759175a574a174b7839783957391739073b753a7539753a253a352537170313210))).map Grid.toRows)
private def box27958_8_gram4_run0 : Option (Grid 12) := box27958_8_gram4_run0Rows.map Grid.ofRows
private theorem box27958_8_gram4_run0_eq : (box27958_8_gram3_left.bind (run row27958Orientation.signs 32 0xa274a754a593a753a543a352a29153714371927152714271423121909270327097b895b873b885b792a5b9759175a574a174b7839783957391739073b753a7539753a253a352537170313210)) = box27958_8_gram4_run0 := by decide +kernel

private def box27958_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram4_run0.bind (run row27958Orientation.signs 6 0xa274a754a593a753a543a352))).map Grid.toRows)
private def box27958_8_gram4_run32 : Option (Grid 12) := box27958_8_gram4_run32Rows.map Grid.ofRows
private theorem box27958_8_gram4_run32_eq : (box27958_8_gram4_run0.bind (run row27958Orientation.signs 6 0xa274a754a593a753a543a352)) = box27958_8_gram4_run32 := by decide +kernel

private theorem box27958_8_gram4_run : box27958_8_gram3_left.bind (run row27958Orientation.signs 38 0xa274a754a593a753a543a352a29153714371927152714271423121909270327097b895b873b885b792a5b9759175a574a174b7839783957391739073b753a7539753a253a352537170313210) = box27958_8_gram4_run32 :=
  run_from_eq row27958Orientation.signs 32 6 0xa274a754a593a753a543a352a29153714371927152714271423121909270327097b895b873b885b792a5b9759175a574a174b7839783957391739073b753a7539753a253a352537170313210 box27958_8_gram4_run0_eq (box27958_8_gram4_run32_eq)

def box27958_8_gram4 : Tree 12 := .close 38 0xa274a754a593a753a543a352a29153714371927152714271423121909270327097b895b873b885b792a5b9759175a574a174b7839783957391739073b753a7539753a253a352537170313210
private theorem box27958_8_gram4_checked : box27958_8_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27958_8_gram4_run (by decide +kernel)

private def box27958_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram3_right.bind (run row27958Orientation.signs 21 0xa2b6ba53b253a253a543a352527121303210b398a395b973b753a543a352527153412130321043713271))).map Grid.toRows)
private def box27958_8_gram5_run0 : Option (Grid 12) := box27958_8_gram5_run0Rows.map Grid.ofRows
private theorem box27958_8_gram5_run0_eq : (box27958_8_gram3_right.bind (run row27958Orientation.signs 21 0xa2b6ba53b253a253a543a352527121303210b398a395b973b753a543a352527153412130321043713271)) = box27958_8_gram5_run0 := by decide +kernel

private theorem box27958_8_gram5_run : box27958_8_gram3_right.bind (run row27958Orientation.signs 21 0xa2b6ba53b253a253a543a352527121303210b398a395b973b753a543a352527153412130321043713271) = box27958_8_gram5_run0 :=
  box27958_8_gram5_run0_eq

def box27958_8_gram5 : Tree 12 := .close 21 0xa2b6ba53b253a253a543a352527121303210b398a395b973b753a543a352527153412130321043713271
private theorem box27958_8_gram5_checked : box27958_8_gram5.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27958_8_gram5_run (by decide +kernel)

def box27958_8_gram3 : Tree 12 := .split 59 0xb398a395b973219095b8b398528792a5a784b973a25392538571847181939175321095b8b39885718193b973a395917595b85287857181939175b75395719271827153412130321095b89573917390739143b781857143719540213095b894b8437597839283b97382738173b7535371327150717031 3 7 (86146124267243) box27958_8_gram4 box27958_8_gram5
private theorem box27958_8_gram3_checked : box27958_8_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27958_8_gram3_run box27958_8_gram3_left_eq box27958_8_gram3_right_eq box27958_8_gram4_checked box27958_8_gram5_checked

def box27958_8_gram1 : Tree 12 := .split 0 0x0 3 7 (68336589121720) box27958_8_gram2 box27958_8_gram3
private theorem box27958_8_gram1_checked : box27958_8_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_8_gram1_run box27958_8_gram1_left_eq box27958_8_gram1_right_eq box27958_8_gram2_checked box27958_8_gram3_checked

private def box27958_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b6a2959475847597839283b973957385738273ba53b753b2539572a3525371827152714271732121303210978392838273425173212130321021733271))).map Grid.toRows)
private def box27958_8_gram6_run0 : Option (Grid 12) := box27958_8_gram6_run0Rows.map Grid.ofRows
private theorem box27958_8_gram6_run0_eq : (box27958_8_gram0_right.bind (run row27958Orientation.signs 32 0x42a994b8a2b6a2959475847597839283b973957385738273ba53b753b2539572a3525371827152714271732121303210978392838273425173212130321021733271)) = box27958_8_gram6_run0 := by decide +kernel

private def box27958_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_8_gram6_run0.bind (run row27958Orientation.signs 1 0x42a9))).map Grid.toRows)
private def box27958_8_gram6_run32 : Option (Grid 12) := box27958_8_gram6_run32Rows.map Grid.ofRows
private theorem box27958_8_gram6_run32_eq : (box27958_8_gram6_run0.bind (run row27958Orientation.signs 1 0x42a9)) = box27958_8_gram6_run32 := by decide +kernel

private theorem box27958_8_gram6_run : box27958_8_gram0_right.bind (run row27958Orientation.signs 33 0x42a994b8a2b6a2959475847597839283b973957385738273ba53b753b2539572a3525371827152714271732121303210978392838273425173212130321021733271) = box27958_8_gram6_run32 :=
  run_from_eq row27958Orientation.signs 32 1 0x42a994b8a2b6a2959475847597839283b973957385738273ba53b753b2539572a3525371827152714271732121303210978392838273425173212130321021733271 box27958_8_gram6_run0_eq (box27958_8_gram6_run32_eq)

def box27958_8_gram6 : Tree 12 := .close 33 0x42a994b8a2b6a2959475847597839283b973957385738273ba53b753b2539572a3525371827152714271732121303210978392838273425173212130321021733271
private theorem box27958_8_gram6_checked : box27958_8_gram6.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_8_gram6_run (by decide +kernel)

def box27958_8_gram0 : Tree 12 := .split 4 0x3210215073518541 3 7 (103955659412766) box27958_8_gram1 box27958_8_gram6
private theorem box27958_8_gram0_checked : box27958_8_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_8_start = true :=
  Tree.checkToFrom_split_eq box27958_8_gram0_run box27958_8_gram0_left_eq box27958_8_gram0_right_eq box27958_8_gram1_checked box27958_8_gram6_checked

def box27958_8 : CoherenceTree 12 := .box box27958_8_gram0

theorem box27958_8_checked : box27958_8.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27958_8_gram0)
    box27958_8_start_eq box27958_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

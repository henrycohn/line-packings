module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box28252_5_start : Option (Grid 12) := box28252_5_startRows.map Grid.ofRows
private theorem box28252_5_start_eq : (some (angleStart row28252Pattern row28252Cuts (207851678114774, 208221114021707))) = box28252_5_start := by decide +kernel

private def box28252_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_start.bind (run row28252Orientation.signs 26 0xa3844280ba908290a48021802130b098a098b7849784718486b3a1936193b483b183b0838143614390438043a091953190318230))).map Grid.toRows)
private def box28252_5_gram0_run0 : Option (Grid 12) := box28252_5_gram0_run0Rows.map Grid.ofRows
private theorem box28252_5_gram0_run0_eq : (box28252_5_start.bind (run row28252Orientation.signs 26 0xa3844280ba908290a48021802130b098a098b7849784718486b3a1936193b483b183b0838143614390438043a091953190318230)) = box28252_5_gram0_run0 := by decide +kernel

private theorem box28252_5_gram0_run : box28252_5_start.bind (run row28252Orientation.signs 26 0xa3844280ba908290a48021802130b098a098b7849784718486b3a1936193b483b183b0838143614390438043a091953190318230) = box28252_5_gram0_run0 :=
  box28252_5_gram0_run0_eq

private def box28252_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram0_run0 0 0 5 6 (146998231493445) false).map Grid.toRows)
private def box28252_5_gram0_left : Option (Grid 12) := box28252_5_gram0_leftRows.map Grid.ofRows
private theorem box28252_5_gram0_left_eq : splitChild? row28252Orientation.signs box28252_5_gram0_run0 0 0 5 6 (146998231493445) false = box28252_5_gram0_left := by decide +kernel

private def box28252_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram0_run0 0 0 5 6 (146998231493445) true).map Grid.toRows)
private def box28252_5_gram0_right : Option (Grid 12) := box28252_5_gram0_rightRows.map Grid.ofRows
private theorem box28252_5_gram0_right_eq : splitChild? row28252Orientation.signs box28252_5_gram0_run0 0 0 5 6 (146998231493445) true = box28252_5_gram0_right := by decide +kernel

private def box28252_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram0_left.bind (run row28252Orientation.signs 6 0xb763756376537563a6b565b3))).map Grid.toRows)
private def box28252_5_gram1_run0 : Option (Grid 12) := box28252_5_gram1_run0Rows.map Grid.ofRows
private theorem box28252_5_gram1_run0_eq : (box28252_5_gram0_left.bind (run row28252Orientation.signs 6 0xb763756376537563a6b565b3)) = box28252_5_gram1_run0 := by decide +kernel

private theorem box28252_5_gram1_run : box28252_5_gram0_left.bind (run row28252Orientation.signs 6 0xb763756376537563a6b565b3) = box28252_5_gram1_run0 :=
  box28252_5_gram1_run0_eq

private def box28252_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram1_run0 0 0 6 10 (1980549315208) false).map Grid.toRows)
private def box28252_5_gram1_left : Option (Grid 12) := box28252_5_gram1_leftRows.map Grid.ofRows
private theorem box28252_5_gram1_left_eq : splitChild? row28252Orientation.signs box28252_5_gram1_run0 0 0 6 10 (1980549315208) false = box28252_5_gram1_left := by decide +kernel

private def box28252_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram1_run0 0 0 6 10 (1980549315208) true).map Grid.toRows)
private def box28252_5_gram1_right : Option (Grid 12) := box28252_5_gram1_rightRows.map Grid.ofRows
private theorem box28252_5_gram1_right_eq : splitChild? row28252Orientation.signs box28252_5_gram1_run0 0 0 6 10 (1980549315208) true = box28252_5_gram1_right := by decide +kernel

private def box28252_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram1_left.bind (run row28252Orientation.signs 3 0x5261619861a9))).map Grid.toRows)
private def box28252_5_gram2_run0 : Option (Grid 12) := box28252_5_gram2_run0Rows.map Grid.ofRows
private theorem box28252_5_gram2_run0_eq : (box28252_5_gram1_left.bind (run row28252Orientation.signs 3 0x5261619861a9)) = box28252_5_gram2_run0 := by decide +kernel

private theorem box28252_5_gram2_run : box28252_5_gram1_left.bind (run row28252Orientation.signs 3 0x5261619861a9) = box28252_5_gram2_run0 :=
  box28252_5_gram2_run0_eq

private def box28252_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram2_run0 0 0 2 5 (-45081496691407) false).map Grid.toRows)
private def box28252_5_gram2_left : Option (Grid 12) := box28252_5_gram2_leftRows.map Grid.ofRows
private theorem box28252_5_gram2_left_eq : splitChild? row28252Orientation.signs box28252_5_gram2_run0 0 0 2 5 (-45081496691407) false = box28252_5_gram2_left := by decide +kernel

private def box28252_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram2_run0 0 0 2 5 (-45081496691407) true).map Grid.toRows)
private def box28252_5_gram2_right : Option (Grid 12) := box28252_5_gram2_rightRows.map Grid.ofRows
private theorem box28252_5_gram2_right_eq : splitChild? row28252Orientation.signs box28252_5_gram2_run0 0 0 2 5 (-45081496691407) true = box28252_5_gram2_right := by decide +kernel

private def box28252_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram2_left.bind (run row28252Orientation.signs 2 0x60535021))).map Grid.toRows)
private def box28252_5_gram3_run0 : Option (Grid 12) := box28252_5_gram3_run0Rows.map Grid.ofRows
private theorem box28252_5_gram3_run0_eq : (box28252_5_gram2_left.bind (run row28252Orientation.signs 2 0x60535021)) = box28252_5_gram3_run0 := by decide +kernel

private theorem box28252_5_gram3_run : box28252_5_gram2_left.bind (run row28252Orientation.signs 2 0x60535021) = box28252_5_gram3_run0 :=
  box28252_5_gram3_run0_eq

private def box28252_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram3_run0 0 0 7 11 (-43227895082184) false).map Grid.toRows)
private def box28252_5_gram3_left : Option (Grid 12) := box28252_5_gram3_leftRows.map Grid.ofRows
private theorem box28252_5_gram3_left_eq : splitChild? row28252Orientation.signs box28252_5_gram3_run0 0 0 7 11 (-43227895082184) false = box28252_5_gram3_left := by decide +kernel

private def box28252_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_5_gram3_run0 0 0 7 11 (-43227895082184) true).map Grid.toRows)
private def box28252_5_gram3_right : Option (Grid 12) := box28252_5_gram3_rightRows.map Grid.ofRows
private theorem box28252_5_gram3_right_eq : splitChild? row28252Orientation.signs box28252_5_gram3_run0 0 0 7 11 (-43227895082184) true = box28252_5_gram3_right := by decide +kernel

private def box28252_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram3_left.bind (run row28252Orientation.signs 17 0x8074706287a1a1956095718476b3954054a787a575b3b7538541504154a7b7a575b3))).map Grid.toRows)
private def box28252_5_gram4_run0 : Option (Grid 12) := box28252_5_gram4_run0Rows.map Grid.ofRows
private theorem box28252_5_gram4_run0_eq : (box28252_5_gram3_left.bind (run row28252Orientation.signs 17 0x8074706287a1a1956095718476b3954054a787a575b3b7538541504154a7b7a575b3)) = box28252_5_gram4_run0 := by decide +kernel

private theorem box28252_5_gram4_run : box28252_5_gram3_left.bind (run row28252Orientation.signs 17 0x8074706287a1a1956095718476b3954054a787a575b3b7538541504154a7b7a575b3) = box28252_5_gram4_run0 :=
  box28252_5_gram4_run0_eq

def box28252_5_gram4 : Tree 12 := .close 17 0x8074706287a1a1956095718476b3954054a787a575b3b7538541504154a7b7a575b3
private theorem box28252_5_gram4_checked : box28252_5_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box28252_5_gram4_run (by decide +kernel)

private def box28252_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram3_right.bind (run row28252Orientation.signs 10 0xb074b0737062b79097406094b4636472706276b3))).map Grid.toRows)
private def box28252_5_gram5_run0 : Option (Grid 12) := box28252_5_gram5_run0Rows.map Grid.ofRows
private theorem box28252_5_gram5_run0_eq : (box28252_5_gram3_right.bind (run row28252Orientation.signs 10 0xb074b0737062b79097406094b4636472706276b3)) = box28252_5_gram5_run0 := by decide +kernel

private theorem box28252_5_gram5_run : box28252_5_gram3_right.bind (run row28252Orientation.signs 10 0xb074b0737062b79097406094b4636472706276b3) = box28252_5_gram5_run0 :=
  box28252_5_gram5_run0_eq

def box28252_5_gram5 : Tree 12 := .close 10 0xb074b0737062b79097406094b4636472706276b3
private theorem box28252_5_gram5_checked : box28252_5_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box28252_5_gram5_run (by decide +kernel)

def box28252_5_gram3 : Tree 12 := .split 2 0x60535021 7 11 (-43227895082184) box28252_5_gram4 box28252_5_gram5
private theorem box28252_5_gram3_checked : box28252_5_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box28252_5_gram3_run box28252_5_gram3_left_eq box28252_5_gram3_right_eq box28252_5_gram4_checked box28252_5_gram5_checked

private def box28252_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram2_right.bind (run row28252Orientation.signs 20 0xa083a092a352a29132919261526153216198a2746152869152618621428032802180823032656152))).map Grid.toRows)
private def box28252_5_gram6_run0 : Option (Grid 12) := box28252_5_gram6_run0Rows.map Grid.ofRows
private theorem box28252_5_gram6_run0_eq : (box28252_5_gram2_right.bind (run row28252Orientation.signs 20 0xa083a092a352a29132919261526153216198a2746152869152618621428032802180823032656152)) = box28252_5_gram6_run0 := by decide +kernel

private theorem box28252_5_gram6_run : box28252_5_gram2_right.bind (run row28252Orientation.signs 20 0xa083a092a352a29132919261526153216198a2746152869152618621428032802180823032656152) = box28252_5_gram6_run0 :=
  box28252_5_gram6_run0_eq

def box28252_5_gram6 : Tree 12 := .close 20 0xa083a092a352a29132919261526153216198a2746152869152618621428032802180823032656152
private theorem box28252_5_gram6_checked : box28252_5_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_5_gram6_run (by decide +kernel)

def box28252_5_gram2 : Tree 12 := .split 3 0x5261619861a9 2 5 (-45081496691407) box28252_5_gram3 box28252_5_gram6
private theorem box28252_5_gram2_checked : box28252_5_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_5_gram2_run box28252_5_gram2_left_eq box28252_5_gram2_right_eq box28252_5_gram3_checked box28252_5_gram6_checked

private def box28252_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram1_right.bind (run row28252Orientation.signs 32 0x52102187529650969284718492748274607297a187a182a170919781a281956182a061a9a1b57184a274a6b3ba6387a1a091a9815261a651874161a9b198a1b571a4a384ba63b980a480a380b0a8b198a081b980b0a8a1b5a365ba63))).map Grid.toRows)
private def box28252_5_gram7_run0 : Option (Grid 12) := box28252_5_gram7_run0Rows.map Grid.ofRows
private theorem box28252_5_gram7_run0_eq : (box28252_5_gram1_right.bind (run row28252Orientation.signs 32 0x52102187529650969284718492748274607297a187a182a170919781a281956182a061a9a1b57184a274a6b3ba6387a1a091a9815261a651874161a9b198a1b571a4a384ba63b980a480a380b0a8b198a081b980b0a8a1b5a365ba63)) = box28252_5_gram7_run0 := by decide +kernel

private def box28252_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram7_run0.bind (run row28252Orientation.signs 14 0x52102187529650969284718492748274607297a187a182a170919781))).map Grid.toRows)
private def box28252_5_gram7_run32 : Option (Grid 12) := box28252_5_gram7_run32Rows.map Grid.ofRows
private theorem box28252_5_gram7_run32_eq : (box28252_5_gram7_run0.bind (run row28252Orientation.signs 14 0x52102187529650969284718492748274607297a187a182a170919781)) = box28252_5_gram7_run32 := by decide +kernel

private theorem box28252_5_gram7_run : box28252_5_gram1_right.bind (run row28252Orientation.signs 46 0x52102187529650969284718492748274607297a187a182a170919781a281956182a061a9a1b57184a274a6b3ba6387a1a091a9815261a651874161a9b198a1b571a4a384ba63b980a480a380b0a8b198a081b980b0a8a1b5a365ba63) = box28252_5_gram7_run32 :=
  run_from_eq row28252Orientation.signs 32 14 0x52102187529650969284718492748274607297a187a182a170919781a281956182a061a9a1b57184a274a6b3ba6387a1a091a9815261a651874161a9b198a1b571a4a384ba63b980a480a380b0a8b198a081b980b0a8a1b5a365ba63 box28252_5_gram7_run0_eq (box28252_5_gram7_run32_eq)

def box28252_5_gram7 : Tree 12 := .close 46 0x52102187529650969284718492748274607297a187a182a170919781a281956182a061a9a1b57184a274a6b3ba6387a1a091a9815261a651874161a9b198a1b571a4a384ba63b980a480a380b0a8b198a081b980b0a8a1b5a365ba63
private theorem box28252_5_gram7_checked : box28252_5_gram7.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_5_gram7_run (by decide +kernel)

def box28252_5_gram1 : Tree 12 := .split 6 0xb763756376537563a6b565b3 6 10 (1980549315208) box28252_5_gram2 box28252_5_gram7
private theorem box28252_5_gram1_checked : box28252_5_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_5_gram1_run box28252_5_gram1_left_eq box28252_5_gram1_right_eq box28252_5_gram2_checked box28252_5_gram7_checked

private def box28252_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_5_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3))).map Grid.toRows)
private def box28252_5_gram8_run0 : Option (Grid 12) := box28252_5_gram8_run0Rows.map Grid.ofRows
private theorem box28252_5_gram8_run0_eq : (box28252_5_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3)) = box28252_5_gram8_run0 := by decide +kernel

private theorem box28252_5_gram8_run : box28252_5_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3) = box28252_5_gram8_run0 :=
  box28252_5_gram8_run0_eq

def box28252_5_gram8 : Tree 12 := .close 2 0xb36565b3
private theorem box28252_5_gram8_checked : box28252_5_gram8.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_5_gram8_run (by decide +kernel)

def box28252_5_gram0 : Tree 12 := .split 26 0xa3844280ba908290a48021802130b098a098b7849784718486b3a1936193b483b183b0838143614390438043a091953190318230 5 6 (146998231493445) box28252_5_gram1 box28252_5_gram8
private theorem box28252_5_gram0_checked : box28252_5_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_5_start = true :=
  Tree.checkToFrom_split_eq box28252_5_gram0_run box28252_5_gram0_left_eq box28252_5_gram0_right_eq box28252_5_gram1_checked box28252_5_gram8_checked

def box28252_5 : CoherenceTree 12 := .box box28252_5_gram0

theorem box28252_5_checked : box28252_5.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box28252_5_gram0)
    box28252_5_start_eq box28252_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box16955_1_start : Option (Grid 12) := box16955_1_startRows.map Grid.ofRows
private theorem box16955_1_start_eq : (some (angleStart row16955Pattern row16955Cuts (204526754952379, 204896190859312))) = box16955_1_start := by decide +kernel

private def box16955_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_start.bind (run row16955Orientation.signs 7 0xa1864021214061a8a8b66542a042))).map Grid.toRows)
private def box16955_1_gram0_run0 : Option (Grid 12) := box16955_1_gram0_run0Rows.map Grid.ofRows
private theorem box16955_1_gram0_run0_eq : (box16955_1_start.bind (run row16955Orientation.signs 7 0xa1864021214061a8a8b66542a042)) = box16955_1_gram0_run0 := by decide +kernel

private theorem box16955_1_gram0_run : box16955_1_start.bind (run row16955Orientation.signs 7 0xa1864021214061a8a8b66542a042) = box16955_1_gram0_run0 :=
  box16955_1_gram0_run0_eq

private def box16955_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_1_gram0_run0 0 0 0 4 (66725396710347) false).map Grid.toRows)
private def box16955_1_gram0_left : Option (Grid 12) := box16955_1_gram0_leftRows.map Grid.ofRows
private theorem box16955_1_gram0_left_eq : splitChild? row16955Orientation.signs box16955_1_gram0_run0 0 0 0 4 (66725396710347) false = box16955_1_gram0_left := by decide +kernel

private def box16955_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_1_gram0_run0 0 0 0 4 (66725396710347) true).map Grid.toRows)
private def box16955_1_gram0_right : Option (Grid 12) := box16955_1_gram0_rightRows.map Grid.ofRows
private theorem box16955_1_gram0_right_eq : splitChild? row16955Orientation.signs box16955_1_gram0_run0 0 0 0 4 (66725396710347) true = box16955_1_gram0_right := by decide +kernel

private def box16955_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064))).map Grid.toRows)
private def box16955_1_gram1_run0 : Option (Grid 12) := box16955_1_gram1_run0Rows.map Grid.ofRows
private theorem box16955_1_gram1_run0_eq : (box16955_1_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064)) = box16955_1_gram1_run0 := by decide +kernel

private theorem box16955_1_gram1_run : box16955_1_gram0_left.bind (run row16955Orientation.signs 4 0xa086607270427064) = box16955_1_gram1_run0 :=
  box16955_1_gram1_run0_eq

private def box16955_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_1_gram1_run0 0 0 0 4 (41239463317116) false).map Grid.toRows)
private def box16955_1_gram1_left : Option (Grid 12) := box16955_1_gram1_leftRows.map Grid.ofRows
private theorem box16955_1_gram1_left_eq : splitChild? row16955Orientation.signs box16955_1_gram1_run0 0 0 0 4 (41239463317116) false = box16955_1_gram1_left := by decide +kernel

private def box16955_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_1_gram1_run0 0 0 0 4 (41239463317116) true).map Grid.toRows)
private def box16955_1_gram1_right : Option (Grid 12) := box16955_1_gram1_rightRows.map Grid.ofRows
private theorem box16955_1_gram1_right_eq : splitChild? row16955Orientation.signs box16955_1_gram1_run0 0 0 0 4 (41239463317116) true = box16955_1_gram1_right := by decide +kernel

private def box16955_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_gram1_left.bind (run row16955Orientation.signs 17 0x42a5a2405420a08650a4542080a6a08650a4807254328271a0414321324021404310))).map Grid.toRows)
private def box16955_1_gram2_run0 : Option (Grid 12) := box16955_1_gram2_run0Rows.map Grid.ofRows
private theorem box16955_1_gram2_run0_eq : (box16955_1_gram1_left.bind (run row16955Orientation.signs 17 0x42a5a2405420a08650a4542080a6a08650a4807254328271a0414321324021404310)) = box16955_1_gram2_run0 := by decide +kernel

private theorem box16955_1_gram2_run : box16955_1_gram1_left.bind (run row16955Orientation.signs 17 0x42a5a2405420a08650a4542080a6a08650a4807254328271a0414321324021404310) = box16955_1_gram2_run0 :=
  box16955_1_gram2_run0_eq

def box16955_1_gram2 : Tree 12 := .close 17 0x42a5a2405420a08650a4542080a6a08650a4807254328271a0414321324021404310
private theorem box16955_1_gram2_checked : box16955_1_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box16955_1_gram2_run (by decide +kernel)

private def box16955_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310))).map Grid.toRows)
private def box16955_1_gram3_run0 : Option (Grid 12) := box16955_1_gram3_run0Rows.map Grid.ofRows
private theorem box16955_1_gram3_run0_eq : (box16955_1_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310)) = box16955_1_gram3_run0 := by decide +kernel

private theorem box16955_1_gram3_run : box16955_1_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310) = box16955_1_gram3_run0 :=
  box16955_1_gram3_run0_eq

def box16955_1_gram3 : Tree 12 := .close 6 0x42a55432a241324021404310
private theorem box16955_1_gram3_checked : box16955_1_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_1_gram3_run (by decide +kernel)

def box16955_1_gram1 : Tree 12 := .split 4 0xa086607270427064 0 4 (41239463317116) box16955_1_gram2 box16955_1_gram3
private theorem box16955_1_gram1_checked : box16955_1_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_1_gram1_run box16955_1_gram1_left_eq box16955_1_gram1_right_eq box16955_1_gram2_checked box16955_1_gram3_checked

private def box16955_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_gram0_right.bind (run row16955Orientation.signs 32 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b4602140b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216340214043105497b0a680a67164706461426042a041402194602140))).map Grid.toRows)
private def box16955_1_gram4_run0 : Option (Grid 12) := box16955_1_gram4_run0Rows.map Grid.ofRows
private theorem box16955_1_gram4_run0_eq : (box16955_1_gram0_right.bind (run row16955Orientation.signs 32 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b4602140b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216340214043105497b0a680a67164706461426042a041402194602140)) = box16955_1_gram4_run0 := by decide +kernel

private def box16955_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_1_gram4_run0.bind (run row16955Orientation.signs 28 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b460))).map Grid.toRows)
private def box16955_1_gram4_run32 : Option (Grid 12) := box16955_1_gram4_run32Rows.map Grid.ofRows
private theorem box16955_1_gram4_run32_eq : (box16955_1_gram4_run0.bind (run row16955Orientation.signs 28 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b460)) = box16955_1_gram4_run32 := by decide +kernel

private theorem box16955_1_gram4_run : box16955_1_gram0_right.bind (run row16955Orientation.signs 60 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b4602140b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216340214043105497b0a680a67164706461426042a041402194602140) = box16955_1_gram4_run32 :=
  run_from_eq row16955Orientation.signs 32 28 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b4602140b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216340214043105497b0a680a67164706461426042a041402194602140 box16955_1_gram4_run0_eq (box16955_1_gram4_run32_eq)

def box16955_1_gram4 : Tree 12 := .close 60 0xb286b2a5a25486b2b682b5628271214054ba82b6b286b2a57164a2546142b281b560b4605497a286b086b1a480728271402165909760b4602140b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216340214043105497b0a680a67164706461426042a041402194602140
private theorem box16955_1_gram4_checked : box16955_1_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box16955_1_gram4_run (by decide +kernel)

def box16955_1_gram0 : Tree 12 := .split 7 0xa1864021214061a8a8b66542a042 0 4 (66725396710347) box16955_1_gram1 box16955_1_gram4
private theorem box16955_1_gram0_checked : box16955_1_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_1_start = true :=
  Tree.checkToFrom_split_eq box16955_1_gram0_run box16955_1_gram0_left_eq box16955_1_gram0_right_eq box16955_1_gram1_checked box16955_1_gram4_checked

def box16955_1 : CoherenceTree 12 := .box box16955_1_gram0

theorem box16955_1_checked : box16955_1.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box16955_1_gram0)
    box16955_1_start_eq box16955_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

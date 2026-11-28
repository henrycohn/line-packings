module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box16955_2_start : Option (Grid 12) := box16955_2_startRows.map Grid.ofRows
private theorem box16955_2_start_eq : (some (angleStart row16955Pattern row16955Cuts (204896190859312, 205265626766245))) = box16955_2_start := by decide +kernel

private def box16955_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542))).map Grid.toRows)
private def box16955_2_gram0_run0 : Option (Grid 12) := box16955_2_gram0_run0Rows.map Grid.ofRows
private theorem box16955_2_gram0_run0_eq : (box16955_2_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542)) = box16955_2_gram0_run0 := by decide +kernel

private theorem box16955_2_gram0_run : box16955_2_start.bind (run row16955Orientation.signs 4 0x40212140a8b66542) = box16955_2_gram0_run0 :=
  box16955_2_gram0_run0_eq

private def box16955_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_2_gram0_run0 0 0 0 4 (67081718698506) false).map Grid.toRows)
private def box16955_2_gram0_left : Option (Grid 12) := box16955_2_gram0_leftRows.map Grid.ofRows
private theorem box16955_2_gram0_left_eq : splitChild? row16955Orientation.signs box16955_2_gram0_run0 0 0 0 4 (67081718698506) false = box16955_2_gram0_left := by decide +kernel

private def box16955_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_2_gram0_run0 0 0 0 4 (67081718698506) true).map Grid.toRows)
private def box16955_2_gram0_right : Option (Grid 12) := box16955_2_gram0_rightRows.map Grid.ofRows
private theorem box16955_2_gram0_right_eq : splitChild? row16955Orientation.signs box16955_2_gram0_run0 0 0 0 4 (67081718698506) true = box16955_2_gram0_right := by decide +kernel

private def box16955_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram0_left.bind (run row16955Orientation.signs 4 0xb096a18670646142))).map Grid.toRows)
private def box16955_2_gram1_run0 : Option (Grid 12) := box16955_2_gram1_run0Rows.map Grid.ofRows
private theorem box16955_2_gram1_run0_eq : (box16955_2_gram0_left.bind (run row16955Orientation.signs 4 0xb096a18670646142)) = box16955_2_gram1_run0 := by decide +kernel

private theorem box16955_2_gram1_run : box16955_2_gram0_left.bind (run row16955Orientation.signs 4 0xb096a18670646142) = box16955_2_gram1_run0 :=
  box16955_2_gram1_run0_eq

private def box16955_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_2_gram1_run0 0 0 0 4 (41954991927574) false).map Grid.toRows)
private def box16955_2_gram1_left : Option (Grid 12) := box16955_2_gram1_leftRows.map Grid.ofRows
private theorem box16955_2_gram1_left_eq : splitChild? row16955Orientation.signs box16955_2_gram1_run0 0 0 0 4 (41954991927574) false = box16955_2_gram1_left := by decide +kernel

private def box16955_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_2_gram1_run0 0 0 0 4 (41954991927574) true).map Grid.toRows)
private def box16955_2_gram1_right : Option (Grid 12) := box16955_2_gram1_rightRows.map Grid.ofRows
private theorem box16955_2_gram1_right_eq : splitChild? row16955Orientation.signs box16955_2_gram1_run0 0 0 0 4 (41954991927574) true = box16955_2_gram1_right := by decide +kernel

private def box16955_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram1_left.bind (run row16955Orientation.signs 23 0x50a4a054504254ba50a4b560b460a0b6b08650a4654254325097b0a680a6a08660727042a0414321324021404310))).map Grid.toRows)
private def box16955_2_gram2_run0 : Option (Grid 12) := box16955_2_gram2_run0Rows.map Grid.ofRows
private theorem box16955_2_gram2_run0_eq : (box16955_2_gram1_left.bind (run row16955Orientation.signs 23 0x50a4a054504254ba50a4b560b460a0b6b08650a4654254325097b0a680a6a08660727042a0414321324021404310)) = box16955_2_gram2_run0 := by decide +kernel

private theorem box16955_2_gram2_run : box16955_2_gram1_left.bind (run row16955Orientation.signs 23 0x50a4a054504254ba50a4b560b460a0b6b08650a4654254325097b0a680a6a08660727042a0414321324021404310) = box16955_2_gram2_run0 :=
  box16955_2_gram2_run0_eq

def box16955_2_gram2 : Tree 12 := .close 23 0x50a4a054504254ba50a4b560b460a0b6b08650a4654254325097b0a680a6a08660727042a0414321324021404310
private theorem box16955_2_gram2_checked : box16955_2_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box16955_2_gram2_run (by decide +kernel)

private def box16955_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310))).map Grid.toRows)
private def box16955_2_gram3_run0 : Option (Grid 12) := box16955_2_gram3_run0Rows.map Grid.ofRows
private theorem box16955_2_gram3_run0_eq : (box16955_2_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310)) = box16955_2_gram3_run0 := by decide +kernel

private theorem box16955_2_gram3_run : box16955_2_gram1_right.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310) = box16955_2_gram3_run0 :=
  box16955_2_gram3_run0_eq

def box16955_2_gram3 : Tree 12 := .close 6 0x42a55432a241324021404310
private theorem box16955_2_gram3_checked : box16955_2_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_2_gram3_run (by decide +kernel)

def box16955_2_gram1 : Tree 12 := .split 4 0xb096a18670646142 0 4 (41954991927574) box16955_2_gram2 box16955_2_gram3
private theorem box16955_2_gram1_checked : box16955_2_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_2_gram1_run box16955_2_gram1_left_eq box16955_2_gram1_right_eq box16955_2_gram2_checked box16955_2_gram3_checked

private def box16955_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram0_right.bind (run row16955Orientation.signs 32 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216590214073104310b0a680a67164504361427042a041402121405497a18670646172604240219460634021404310))).map Grid.toRows)
private def box16955_2_gram4_run0 : Option (Grid 12) := box16955_2_gram4_run0Rows.map Grid.ofRows
private theorem box16955_2_gram4_run0_eq : (box16955_2_gram0_right.bind (run row16955Orientation.signs 32 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216590214073104310b0a680a67164504361427042a041402121405497a18670646172604240219460634021404310)) = box16955_2_gram4_run0 := by decide +kernel

private def box16955_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram4_run0.bind (run row16955Orientation.signs 32 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164))).map Grid.toRows)
private def box16955_2_gram4_run32 : Option (Grid 12) := box16955_2_gram4_run32Rows.map Grid.ofRows
private theorem box16955_2_gram4_run32_eq : (box16955_2_gram4_run0.bind (run row16955Orientation.signs 32 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164)) = box16955_2_gram4_run32 := by decide +kernel

private def box16955_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_2_gram4_run32.bind (run row16955Orientation.signs 11 0xb286b2a5a284a25486b284b2b682b4828472b5628271))).map Grid.toRows)
private def box16955_2_gram4_run64 : Option (Grid 12) := box16955_2_gram4_run64Rows.map Grid.ofRows
private theorem box16955_2_gram4_run64_eq : (box16955_2_gram4_run32.bind (run row16955Orientation.signs 11 0xb286b2a5a284a25486b284b2b682b4828472b5628271)) = box16955_2_gram4_run64 := by decide +kernel

private theorem box16955_2_gram4_run : box16955_2_gram0_right.bind (run row16955Orientation.signs 75 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216590214073104310b0a680a67164504361427042a041402121405497a18670646172604240219460634021404310) = box16955_2_gram4_run64 :=
  run_from_eq row16955Orientation.signs 32 43 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216590214073104310b0a680a67164504361427042a041402121405497a18670646172604240219460634021404310 box16955_2_gram4_run0_eq (run_from_eq row16955Orientation.signs 32 11 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164 box16955_2_gram4_run32_eq (box16955_2_gram4_run64_eq))

def box16955_2_gram4 : Tree 12 := .close 75 0xb286b2a5a284a25486b284b2b682b4828472b5628271842154ba82b6b286b2a5a254b493b281b560b4602140431054bab397a286b086b1a4807282716590b760b560b46080b6b2a6b0a65096a286a186b086a0867164b493b56350438072607261427042827140216590214073104310b0a680a67164504361427042a041402121405497a18670646172604240219460634021404310
private theorem box16955_2_gram4_checked : box16955_2_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box16955_2_gram4_run (by decide +kernel)

def box16955_2_gram0 : Tree 12 := .split 4 0x40212140a8b66542 0 4 (67081718698506) box16955_2_gram1 box16955_2_gram4
private theorem box16955_2_gram0_checked : box16955_2_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_2_start = true :=
  Tree.checkToFrom_split_eq box16955_2_gram0_run box16955_2_gram0_left_eq box16955_2_gram0_right_eq box16955_2_gram1_checked box16955_2_gram4_checked

def box16955_2 : CoherenceTree 12 := .box box16955_2_gram0

theorem box16955_2_checked : box16955_2.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box16955_2_gram0)
    box16955_2_start_eq box16955_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

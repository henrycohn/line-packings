module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box9686_2_start : Option (Grid 12) := box9686_2_startRows.map Grid.ofRows
private theorem box9686_2_start_eq : (some (angleStart row9686Pattern row9686Cuts (206743370393976, 207482242207841))) = box9686_2_start := by decide +kernel

private def box9686_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_start.bind (run row9686Orientation.signs 11 0x40314380431040314380431040314380431074a64021))).map Grid.toRows)
private def box9686_2_gram0_run0 : Option (Grid 12) := box9686_2_gram0_run0Rows.map Grid.ofRows
private theorem box9686_2_gram0_run0_eq : (box9686_2_start.bind (run row9686Orientation.signs 11 0x40314380431040314380431040314380431074a64021)) = box9686_2_gram0_run0 := by decide +kernel

private theorem box9686_2_gram0_run : box9686_2_start.bind (run row9686Orientation.signs 11 0x40314380431040314380431040314380431074a64021) = box9686_2_gram0_run0 :=
  box9686_2_gram0_run0_eq

private def box9686_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_2_gram0_run0 0 0 3 4 (97697581364108) false).map Grid.toRows)
private def box9686_2_gram0_left : Option (Grid 12) := box9686_2_gram0_leftRows.map Grid.ofRows
private theorem box9686_2_gram0_left_eq : splitChild? row9686Orientation.signs box9686_2_gram0_run0 0 0 3 4 (97697581364108) false = box9686_2_gram0_left := by decide +kernel

private def box9686_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_2_gram0_run0 0 0 3 4 (97697581364108) true).map Grid.toRows)
private def box9686_2_gram0_right : Option (Grid 12) := box9686_2_gram0_rightRows.map Grid.ofRows
private theorem box9686_2_gram0_right_eq : splitChild? row9686Orientation.signs box9686_2_gram0_run0 0 0 3 4 (97697581364108) true = box9686_2_gram0_right := by decide +kernel

private def box9686_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram0_left.bind (run row9686Orientation.signs 32 0x864282b68642b27182403240213082b68642b27140314380824032402130b184b47672644031438074a9a49774a9a4978231403143803240214074a9a497918381438241403121403210))).map Grid.toRows)
private def box9686_2_gram1_run0 : Option (Grid 12) := box9686_2_gram1_run0Rows.map Grid.ofRows
private theorem box9686_2_gram1_run0_eq : (box9686_2_gram0_left.bind (run row9686Orientation.signs 32 0x864282b68642b27182403240213082b68642b27140314380824032402130b184b47672644031438074a9a49774a9a4978231403143803240214074a9a497918381438241403121403210)) = box9686_2_gram1_run0 := by decide +kernel

private def box9686_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram1_run0.bind (run row9686Orientation.signs 5 0x864282b68642b2718240))).map Grid.toRows)
private def box9686_2_gram1_run32 : Option (Grid 12) := box9686_2_gram1_run32Rows.map Grid.ofRows
private theorem box9686_2_gram1_run32_eq : (box9686_2_gram1_run0.bind (run row9686Orientation.signs 5 0x864282b68642b2718240)) = box9686_2_gram1_run32 := by decide +kernel

private theorem box9686_2_gram1_run : box9686_2_gram0_left.bind (run row9686Orientation.signs 37 0x864282b68642b27182403240213082b68642b27140314380824032402130b184b47672644031438074a9a49774a9a4978231403143803240214074a9a497918381438241403121403210) = box9686_2_gram1_run32 :=
  run_from_eq row9686Orientation.signs 32 5 0x864282b68642b27182403240213082b68642b27140314380824032402130b184b47672644031438074a9a49774a9a4978231403143803240214074a9a497918381438241403121403210 box9686_2_gram1_run0_eq (box9686_2_gram1_run32_eq)

private def box9686_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_2_gram1_run32 0 0 4 7 (-91121669732354) false).map Grid.toRows)
private def box9686_2_gram1_left : Option (Grid 12) := box9686_2_gram1_leftRows.map Grid.ofRows
private theorem box9686_2_gram1_left_eq : splitChild? row9686Orientation.signs box9686_2_gram1_run32 0 0 4 7 (-91121669732354) false = box9686_2_gram1_left := by decide +kernel

private def box9686_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_2_gram1_run32 0 0 4 7 (-91121669732354) true).map Grid.toRows)
private def box9686_2_gram1_right : Option (Grid 12) := box9686_2_gram1_rightRows.map Grid.ofRows
private theorem box9686_2_gram1_right_eq : splitChild? row9686Orientation.signs box9686_2_gram1_run32 0 0 4 7 (-91121669732354) true = box9686_2_gram1_right := by decide +kernel

private def box9686_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram1_left.bind (run row9686Orientation.signs 32 0x42b882b6b2a5ba64a243b4a23210a697a49721b6a2b5ba756194b284b18496748674b2749174ba6472647293924375ba74a9a697a49782b6b476927696748674b274726474a9a497b487))).map Grid.toRows)
private def box9686_2_gram2_run0 : Option (Grid 12) := box9686_2_gram2_run0Rows.map Grid.ofRows
private theorem box9686_2_gram2_run0_eq : (box9686_2_gram1_left.bind (run row9686Orientation.signs 32 0x42b882b6b2a5ba64a243b4a23210a697a49721b6a2b5ba756194b284b18496748674b2749174ba6472647293924375ba74a9a697a49782b6b476927696748674b274726474a9a497b487)) = box9686_2_gram2_run0 := by decide +kernel

private def box9686_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram2_run0.bind (run row9686Orientation.signs 5 0x42b882b6b2a5ba64a243))).map Grid.toRows)
private def box9686_2_gram2_run32 : Option (Grid 12) := box9686_2_gram2_run32Rows.map Grid.ofRows
private theorem box9686_2_gram2_run32_eq : (box9686_2_gram2_run0.bind (run row9686Orientation.signs 5 0x42b882b6b2a5ba64a243)) = box9686_2_gram2_run32 := by decide +kernel

private theorem box9686_2_gram2_run : box9686_2_gram1_left.bind (run row9686Orientation.signs 37 0x42b882b6b2a5ba64a243b4a23210a697a49721b6a2b5ba756194b284b18496748674b2749174ba6472647293924375ba74a9a697a49782b6b476927696748674b274726474a9a497b487) = box9686_2_gram2_run32 :=
  run_from_eq row9686Orientation.signs 32 5 0x42b882b6b2a5ba64a243b4a23210a697a49721b6a2b5ba756194b284b18496748674b2749174ba6472647293924375ba74a9a697a49782b6b476927696748674b274726474a9a497b487 box9686_2_gram2_run0_eq (box9686_2_gram2_run32_eq)

def box9686_2_gram2 : Tree 12 := .close 37 0x42b882b6b2a5ba64a243b4a23210a697a49721b6a2b5ba756194b284b18496748674b2749174ba6472647293924375ba74a9a697a49782b6b476927696748674b274726474a9a497b487
private theorem box9686_2_gram2_checked : box9686_2_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_2_gram2_run (by decide +kernel)

private def box9686_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram1_right.bind (run row9686Orientation.signs 16 0x407370437042403143a772939243a3429276a2b5b274ba64b476a47696747264))).map Grid.toRows)
private def box9686_2_gram3_run0 : Option (Grid 12) := box9686_2_gram3_run0Rows.map Grid.ofRows
private theorem box9686_2_gram3_run0_eq : (box9686_2_gram1_right.bind (run row9686Orientation.signs 16 0x407370437042403143a772939243a3429276a2b5b274ba64b476a47696747264)) = box9686_2_gram3_run0 := by decide +kernel

private theorem box9686_2_gram3_run : box9686_2_gram1_right.bind (run row9686Orientation.signs 16 0x407370437042403143a772939243a3429276a2b5b274ba64b476a47696747264) = box9686_2_gram3_run0 :=
  box9686_2_gram3_run0_eq

def box9686_2_gram3 : Tree 12 := .close 16 0x407370437042403143a772939243a3429276a2b5b274ba64b476a47696747264
private theorem box9686_2_gram3_checked : box9686_2_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_2_gram3_run (by decide +kernel)

def box9686_2_gram1 : Tree 12 := .split 37 0x864282b68642b27182403240213082b68642b27140314380824032402130b184b47672644031438074a9a49774a9a4978231403143803240214074a9a497918381438241403121403210 4 7 (-91121669732354) box9686_2_gram2 box9686_2_gram3
private theorem box9686_2_gram1_checked : box9686_2_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_2_gram1_run box9686_2_gram1_left_eq box9686_2_gram1_right_eq box9686_2_gram2_checked box9686_2_gram3_checked

private def box9686_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_2_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b1638143214363424031324043103210b46340314310))).map Grid.toRows)
private def box9686_2_gram4_run0 : Option (Grid 12) := box9686_2_gram4_run0Rows.map Grid.ofRows
private theorem box9686_2_gram4_run0_eq : (box9686_2_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b1638143214363424031324043103210b46340314310)) = box9686_2_gram4_run0 := by decide +kernel

private theorem box9686_2_gram4_run : box9686_2_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b1638143214363424031324043103210b46340314310) = box9686_2_gram4_run0 :=
  box9686_2_gram4_run0_eq

def box9686_2_gram4 : Tree 12 := .close 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b1638143214363424031324043103210b46340314310
private theorem box9686_2_gram4_checked : box9686_2_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_2_gram4_run (by decide +kernel)

def box9686_2_gram0 : Tree 12 := .split 11 0x40314380431040314380431040314380431074a64021 3 4 (97697581364108) box9686_2_gram1 box9686_2_gram4
private theorem box9686_2_gram0_checked : box9686_2_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_2_start = true :=
  Tree.checkToFrom_split_eq box9686_2_gram0_run box9686_2_gram0_left_eq box9686_2_gram0_right_eq box9686_2_gram1_checked box9686_2_gram4_checked

def box9686_2 : CoherenceTree 12 := .box box9686_2_gram0

theorem box9686_2_checked : box9686_2.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box9686_2_gram0)
    box9686_2_start_eq box9686_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

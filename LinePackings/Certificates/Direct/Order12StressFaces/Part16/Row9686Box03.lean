module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box9686_3_start : Option (Grid 12) := box9686_3_startRows.map Grid.ofRows
private theorem box9686_3_start_eq : (some (angleStart row9686Pattern row9686Cuts (207482242207841, 208221114021707))) = box9686_3_start := by decide +kernel

private def box9686_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_start.bind (run row9686Orientation.signs 24 0x4031438043104031438043104031438043107083403143804310403143804310403143804310b9a774a6ba7587b34021))).map Grid.toRows)
private def box9686_3_gram0_run0 : Option (Grid 12) := box9686_3_gram0_run0Rows.map Grid.ofRows
private theorem box9686_3_gram0_run0_eq : (box9686_3_start.bind (run row9686Orientation.signs 24 0x4031438043104031438043104031438043107083403143804310403143804310403143804310b9a774a6ba7587b34021)) = box9686_3_gram0_run0 := by decide +kernel

private theorem box9686_3_gram0_run : box9686_3_start.bind (run row9686Orientation.signs 24 0x4031438043104031438043104031438043107083403143804310403143804310403143804310b9a774a6ba7587b34021) = box9686_3_gram0_run0 :=
  box9686_3_gram0_run0_eq

private def box9686_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_3_gram0_run0 0 0 3 4 (99667628043761) false).map Grid.toRows)
private def box9686_3_gram0_left : Option (Grid 12) := box9686_3_gram0_leftRows.map Grid.ofRows
private theorem box9686_3_gram0_left_eq : splitChild? row9686Orientation.signs box9686_3_gram0_run0 0 0 3 4 (99667628043761) false = box9686_3_gram0_left := by decide +kernel

private def box9686_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_3_gram0_run0 0 0 3 4 (99667628043761) true).map Grid.toRows)
private def box9686_3_gram0_right : Option (Grid 12) := box9686_3_gram0_rightRows.map Grid.ofRows
private theorem box9686_3_gram0_right_eq : splitChild? row9686Orientation.signs box9686_3_gram0_run0 0 0 3 4 (99667628043761) true = box9686_3_gram0_right := by decide +kernel

private def box9686_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram0_left.bind (run row9686Orientation.signs 23 0xb96482403240b476967474a9a497823140314380213074a9a49740314380324074a9a49781438241403121403210))).map Grid.toRows)
private def box9686_3_gram1_run0 : Option (Grid 12) := box9686_3_gram1_run0Rows.map Grid.ofRows
private theorem box9686_3_gram1_run0_eq : (box9686_3_gram0_left.bind (run row9686Orientation.signs 23 0xb96482403240b476967474a9a497823140314380213074a9a49740314380324074a9a49781438241403121403210)) = box9686_3_gram1_run0 := by decide +kernel

private theorem box9686_3_gram1_run : box9686_3_gram0_left.bind (run row9686Orientation.signs 23 0xb96482403240b476967474a9a497823140314380213074a9a49740314380324074a9a49781438241403121403210) = box9686_3_gram1_run0 :=
  box9686_3_gram1_run0_eq

private def box9686_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_3_gram1_run0 0 0 4 7 (-92763466682955) false).map Grid.toRows)
private def box9686_3_gram1_left : Option (Grid 12) := box9686_3_gram1_leftRows.map Grid.ofRows
private theorem box9686_3_gram1_left_eq : splitChild? row9686Orientation.signs box9686_3_gram1_run0 0 0 4 7 (-92763466682955) false = box9686_3_gram1_left := by decide +kernel

private def box9686_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_3_gram1_run0 0 0 4 7 (-92763466682955) true).map Grid.toRows)
private def box9686_3_gram1_right : Option (Grid 12) := box9686_3_gram1_rightRows.map Grid.ofRows
private theorem box9686_3_gram1_right_eq : splitChild? row9686Orientation.signs box9686_3_gram1_run0 0 0 4 7 (-92763466682955) true = box9686_3_gram1_right := by decide +kernel

private def box9686_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64a073a043a342704275ba74a9a697a49782b6a2b5ba7596748674b274ba647293a07392438642a34275ba74a9a697a497b476927672a49674a274726474a9a497))).map Grid.toRows)
private def box9686_3_gram2_run0 : Option (Grid 12) := box9686_3_gram2_run0Rows.map Grid.ofRows
private theorem box9686_3_gram2_run0_eq : (box9686_3_gram1_left.bind (run row9686Orientation.signs 32 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64a073a043a342704275ba74a9a697a49782b6a2b5ba7596748674b274ba647293a07392438642a34275ba74a9a697a497b476927672a49674a274726474a9a497)) = box9686_3_gram2_run0 := by decide +kernel

private def box9686_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram2_run0.bind (run row9686Orientation.signs 12 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64))).map Grid.toRows)
private def box9686_3_gram2_run32 : Option (Grid 12) := box9686_3_gram2_run32Rows.map Grid.ofRows
private theorem box9686_3_gram2_run32_eq : (box9686_3_gram2_run0.bind (run row9686Orientation.signs 12 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64)) = box9686_3_gram2_run32 := by decide +kernel

private theorem box9686_3_gram2_run : box9686_3_gram1_left.bind (run row9686Orientation.signs 44 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64a073a043a342704275ba74a9a697a49782b6a2b5ba7596748674b274ba647293a07392438642a34275ba74a9a697a497b476927672a49674a274726474a9a497) = box9686_3_gram2_run32 :=
  run_from_eq row9686Orientation.signs 32 12 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64a073a043a342704275ba74a9a697a49782b6a2b5ba7596748674b274ba647293a07392438642a34275ba74a9a697a497b476927672a49674a274726474a9a497 box9686_3_gram2_run0_eq (box9686_3_gram2_run32_eq)

def box9686_3_gram2 : Tree 12 := .close 44 0x40b8b4a2b0624031a24043a7a497a2b5ba7560a4b284ba64a073a043a342704275ba74a9a697a49782b6a2b5ba7596748674b274ba647293a07392438642a34275ba74a9a697a497b476927672a49674a274726474a9a497
private theorem box9686_3_gram2_checked : box9686_3_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_3_gram2_run (by decide +kernel)

private def box9686_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram1_right.bind (run row9686Orientation.signs 32 0x30744073704370424031724043a770a4a07472939243a342a0424031324043a7a2b5b284ba64a073a3427042a49782b674a6a2b5ba6472939243b298a69782b6b476a476927696748674b27472648642))).map Grid.toRows)
private def box9686_3_gram3_run0 : Option (Grid 12) := box9686_3_gram3_run0Rows.map Grid.ofRows
private theorem box9686_3_gram3_run0_eq : (box9686_3_gram1_right.bind (run row9686Orientation.signs 32 0x30744073704370424031724043a770a4a07472939243a342a0424031324043a7a2b5b284ba64a073a3427042a49782b674a6a2b5ba6472939243b298a69782b6b476a476927696748674b27472648642)) = box9686_3_gram3_run0 := by decide +kernel

private def box9686_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram3_run0.bind (run row9686Orientation.signs 8 0x30744073704370424031724043a770a4))).map Grid.toRows)
private def box9686_3_gram3_run32 : Option (Grid 12) := box9686_3_gram3_run32Rows.map Grid.ofRows
private theorem box9686_3_gram3_run32_eq : (box9686_3_gram3_run0.bind (run row9686Orientation.signs 8 0x30744073704370424031724043a770a4)) = box9686_3_gram3_run32 := by decide +kernel

private theorem box9686_3_gram3_run : box9686_3_gram1_right.bind (run row9686Orientation.signs 40 0x30744073704370424031724043a770a4a07472939243a342a0424031324043a7a2b5b284ba64a073a3427042a49782b674a6a2b5ba6472939243b298a69782b6b476a476927696748674b27472648642) = box9686_3_gram3_run32 :=
  run_from_eq row9686Orientation.signs 32 8 0x30744073704370424031724043a770a4a07472939243a342a0424031324043a7a2b5b284ba64a073a3427042a49782b674a6a2b5ba6472939243b298a69782b6b476a476927696748674b27472648642 box9686_3_gram3_run0_eq (box9686_3_gram3_run32_eq)

def box9686_3_gram3 : Tree 12 := .close 40 0x30744073704370424031724043a770a4a07472939243a342a0424031324043a7a2b5b284ba64a073a3427042a49782b674a6a2b5ba6472939243b298a69782b6b476a476927696748674b27472648642
private theorem box9686_3_gram3_checked : box9686_3_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_3_gram3_run (by decide +kernel)

def box9686_3_gram1 : Tree 12 := .split 23 0xb96482403240b476967474a9a497823140314380213074a9a49740314380324074a9a49781438241403121403210 4 7 (-92763466682955) box9686_3_gram2 box9686_3_gram3
private theorem box9686_3_gram1_checked : box9686_3_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_3_gram1_run box9686_3_gram1_left_eq box9686_3_gram1_right_eq box9686_3_gram2_checked box9686_3_gram3_checked

private def box9686_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_3_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b163814321436342403132404310b463403143103210))).map Grid.toRows)
private def box9686_3_gram4_run0 : Option (Grid 12) := box9686_3_gram4_run0Rows.map Grid.ofRows
private theorem box9686_3_gram4_run0_eq : (box9686_3_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b163814321436342403132404310b463403143103210)) = box9686_3_gram4_run0 := by decide +kernel

private theorem box9686_3_gram4_run : box9686_3_gram0_right.bind (run row9686Orientation.signs 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b163814321436342403132404310b463403143103210) = box9686_3_gram4_run0 :=
  box9686_3_gram4_run0_eq

def box9686_3_gram4 : Tree 12 := .close 28 0x40b8b4638043b362b062634260426032b2717261723142314031324021304310b184b163814321436342403132404310b463403143103210
private theorem box9686_3_gram4_checked : box9686_3_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_3_gram4_run (by decide +kernel)

def box9686_3_gram0 : Tree 12 := .split 24 0x4031438043104031438043104031438043107083403143804310403143804310403143804310b9a774a6ba7587b34021 3 4 (99667628043761) box9686_3_gram1 box9686_3_gram4
private theorem box9686_3_gram0_checked : box9686_3_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_3_start = true :=
  Tree.checkToFrom_split_eq box9686_3_gram0_run box9686_3_gram0_left_eq box9686_3_gram0_right_eq box9686_3_gram1_checked box9686_3_gram4_checked

def box9686_3 : CoherenceTree 12 := .box box9686_3_gram0

theorem box9686_3_checked : box9686_3.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box9686_3_gram0)
    box9686_3_start_eq box9686_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

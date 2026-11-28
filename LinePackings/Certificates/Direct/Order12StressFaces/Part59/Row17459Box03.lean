module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box17459_3_start : Option (Grid 12) := box17459_3_startRows.map Grid.ofRows
private theorem box17459_3_start_eq : (some (angleStart row17459Pattern row17459Cuts (206004498580110, 206743370393976))) = box17459_3_start := by decide +kernel

private def box17459_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_start.bind (run row17459Orientation.signs 11 0x2130403150b94391b091b6984253b5439143b382b082))).map Grid.toRows)
private def box17459_3_gram0_run0 : Option (Grid 12) := box17459_3_gram0_run0Rows.map Grid.ofRows
private theorem box17459_3_gram0_run0_eq : (box17459_3_start.bind (run row17459Orientation.signs 11 0x2130403150b94391b091b6984253b5439143b382b082)) = box17459_3_gram0_run0 := by decide +kernel

private theorem box17459_3_gram0_run : box17459_3_start.bind (run row17459Orientation.signs 11 0x2130403150b94391b091b6984253b5439143b382b082) = box17459_3_gram0_run0 :=
  box17459_3_gram0_run0_eq

private def box17459_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_3_gram0_run0 0 0 0 5 (106682746876993) false).map Grid.toRows)
private def box17459_3_gram0_left : Option (Grid 12) := box17459_3_gram0_leftRows.map Grid.ofRows
private theorem box17459_3_gram0_left_eq : splitChild? row17459Orientation.signs box17459_3_gram0_run0 0 0 0 5 (106682746876993) false = box17459_3_gram0_left := by decide +kernel

private def box17459_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_3_gram0_run0 0 0 0 5 (106682746876993) true).map Grid.toRows)
private def box17459_3_gram0_right : Option (Grid 12) := box17459_3_gram0_rightRows.map Grid.ofRows
private theorem box17459_3_gram0_right_eq : splitChild? row17459Orientation.signs box17459_3_gram0_run0 0 0 0 5 (106682746876993) true = box17459_3_gram0_right := by decide +kernel

private theorem box17459_3_gram1_run : box17459_3_gram0_left.bind (run row17459Orientation.signs 0 0x0) = box17459_3_gram0_left :=
  run_from_zero row17459Orientation.signs 0 box17459_3_gram0_left

private def box17459_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_3_gram0_left 0 0 0 5 (65601787079933) false).map Grid.toRows)
private def box17459_3_gram1_left : Option (Grid 12) := box17459_3_gram1_leftRows.map Grid.ofRows
private theorem box17459_3_gram1_left_eq : splitChild? row17459Orientation.signs box17459_3_gram0_left 0 0 0 5 (65601787079933) false = box17459_3_gram1_left := by decide +kernel

private def box17459_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_3_gram0_left 0 0 0 5 (65601787079933) true).map Grid.toRows)
private def box17459_3_gram1_right : Option (Grid 12) := box17459_3_gram1_rightRows.map Grid.ofRows
private theorem box17459_3_gram1_right_eq : splitChild? row17459Orientation.signs box17459_3_gram0_left 0 0 0 5 (65601787079933) true = box17459_3_gram1_right := by decide +kernel

private def box17459_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520))).map Grid.toRows)
private def box17459_3_gram2_run0 : Option (Grid 12) := box17459_3_gram2_run0Rows.map Grid.ofRows
private theorem box17459_3_gram2_run0_eq : (box17459_3_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520)) = box17459_3_gram2_run0 := by decide +kernel

private theorem box17459_3_gram2_run : box17459_3_gram1_left.bind (run row17459Orientation.signs 5 0x90659053506265906520) = box17459_3_gram2_run0 :=
  box17459_3_gram2_run0_eq

def box17459_3_gram2 : Tree 12 := .close 5 0x90659053506265906520
private theorem box17459_3_gram2_checked : box17459_3_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_3_gram2_run (by decide +kernel)

private def box17459_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_gram1_right.bind (run row17459Orientation.signs 19 0x82b78762b2817650829592533250813021303210926580536590213032108095905321505130))).map Grid.toRows)
private def box17459_3_gram3_run0 : Option (Grid 12) := box17459_3_gram3_run0Rows.map Grid.ofRows
private theorem box17459_3_gram3_run0_eq : (box17459_3_gram1_right.bind (run row17459Orientation.signs 19 0x82b78762b2817650829592533250813021303210926580536590213032108095905321505130)) = box17459_3_gram3_run0 := by decide +kernel

private theorem box17459_3_gram3_run : box17459_3_gram1_right.bind (run row17459Orientation.signs 19 0x82b78762b2817650829592533250813021303210926580536590213032108095905321505130) = box17459_3_gram3_run0 :=
  box17459_3_gram3_run0_eq

def box17459_3_gram3 : Tree 12 := .close 19 0x82b78762b2817650829592533250813021303210926580536590213032108095905321505130
private theorem box17459_3_gram3_checked : box17459_3_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_3_gram3_run (by decide +kernel)

def box17459_3_gram1 : Tree 12 := .split 0 0x0 0 5 (65601787079933) box17459_3_gram2 box17459_3_gram3
private theorem box17459_3_gram1_checked : box17459_3_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_3_gram1_run box17459_3_gram1_left_eq box17459_3_gram1_right_eq box17459_3_gram2_checked box17459_3_gram3_checked

private def box17459_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_gram0_right.bind (run row17459Orientation.signs 32 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b481938453925342539143ba428091b2819281403191803240431042109485819384539143809132414031849091802180431076a5805340539143403165904350))).map Grid.toRows)
private def box17459_3_gram4_run0 : Option (Grid 12) := box17459_3_gram4_run0Rows.map Grid.ofRows
private theorem box17459_3_gram4_run0_eq : (box17459_3_gram0_right.bind (run row17459Orientation.signs 32 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b481938453925342539143ba428091b2819281403191803240431042109485819384539143809132414031849091802180431076a5805340539143403165904350)) = box17459_3_gram4_run0 := by decide +kernel

private def box17459_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_gram4_run0.bind (run row17459Orientation.signs 32 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b4))).map Grid.toRows)
private def box17459_3_gram4_run32 : Option (Grid 12) := box17459_3_gram4_run32Rows.map Grid.ofRows
private theorem box17459_3_gram4_run32_eq : (box17459_3_gram4_run0.bind (run row17459Orientation.signs 32 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b4)) = box17459_3_gram4_run32 := by decide +kernel

private def box17459_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_3_gram4_run32.bind (run row17459Orientation.signs 12 0xb086b0949053805380a250a2b672a052b281a0414031b690))).map Grid.toRows)
private def box17459_3_gram4_run64 : Option (Grid 12) := box17459_3_gram4_run64Rows.map Grid.ofRows
private theorem box17459_3_gram4_run64_eq : (box17459_3_gram4_run32.bind (run row17459Orientation.signs 12 0xb086b0949053805380a250a2b672a052b281a0414031b690)) = box17459_3_gram4_run64 := by decide +kernel

private theorem box17459_3_gram4_run : box17459_3_gram0_right.bind (run row17459Orientation.signs 76 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b481938453925342539143ba428091b2819281403191803240431042109485819384539143809132414031849091802180431076a5805340539143403165904350) = box17459_3_gram4_run64 :=
  run_from_eq row17459Orientation.signs 32 44 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b481938453925342539143ba428091b2819281403191803240431042109485819384539143809132414031849091802180431076a5805340539143403165904350 box17459_3_gram4_run0_eq (run_from_eq row17459Orientation.signs 32 12 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b4 box17459_3_gram4_run32_eq (box17459_3_gram4_run64_eq))

def box17459_3_gram4 : Tree 12 := .close 76 0xb086b0949053805380a250a2b672a052b281a0414031b69021804310b287a29682959485a9b4a8b4b09481938453925391439043504387b276a2a1828762ba42b28140319180218032404310b287a29682959485a9b4a8b481938453925342539143ba428091b2819281403191803240431042109485819384539143809132414031849091802180431076a5805340539143403165904350
private theorem box17459_3_gram4_checked : box17459_3_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_3_gram4_run (by decide +kernel)

def box17459_3_gram0 : Tree 12 := .split 11 0x2130403150b94391b091b6984253b5439143b382b082 0 5 (106682746876993) box17459_3_gram1 box17459_3_gram4
private theorem box17459_3_gram0_checked : box17459_3_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_3_start = true :=
  Tree.checkToFrom_split_eq box17459_3_gram0_run box17459_3_gram0_left_eq box17459_3_gram0_right_eq box17459_3_gram1_checked box17459_3_gram4_checked

def box17459_3 : CoherenceTree 12 := .box box17459_3_gram0

theorem box17459_3_checked : box17459_3.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box17459_3_gram0)
    box17459_3_start_eq box17459_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

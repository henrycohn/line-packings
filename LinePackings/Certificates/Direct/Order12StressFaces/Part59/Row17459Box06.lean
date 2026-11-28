module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17459 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17459_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17459Pattern row17459Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17459_6_start : Option (Grid 12) := box17459_6_startRows.map Grid.ofRows
private theorem box17459_6_start_eq : (some (angleStart row17459Pattern row17459Cuts (208221114021707, 208590549928640))) = box17459_6_start := by decide +kernel

private def box17459_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_start.bind (run row17459Orientation.signs 14 0x5098809197a5a9b49143ba42403143b9b698619442538053b382b082))).map Grid.toRows)
private def box17459_6_gram0_run0 : Option (Grid 12) := box17459_6_gram0_run0Rows.map Grid.ofRows
private theorem box17459_6_gram0_run0_eq : (box17459_6_start.bind (run row17459Orientation.signs 14 0x5098809197a5a9b49143ba42403143b9b698619442538053b382b082)) = box17459_6_gram0_run0 := by decide +kernel

private theorem box17459_6_gram0_run : box17459_6_start.bind (run row17459Orientation.signs 14 0x5098809197a5a9b49143ba42403143b9b698619442538053b382b082) = box17459_6_gram0_run0 :=
  box17459_6_gram0_run0_eq

private def box17459_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_6_gram0_run0 0 0 0 5 (105052613264209) false).map Grid.toRows)
private def box17459_6_gram0_left : Option (Grid 12) := box17459_6_gram0_leftRows.map Grid.ofRows
private theorem box17459_6_gram0_left_eq : splitChild? row17459Orientation.signs box17459_6_gram0_run0 0 0 0 5 (105052613264209) false = box17459_6_gram0_left := by decide +kernel

private def box17459_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_6_gram0_run0 0 0 0 5 (105052613264209) true).map Grid.toRows)
private def box17459_6_gram0_right : Option (Grid 12) := box17459_6_gram0_rightRows.map Grid.ofRows
private theorem box17459_6_gram0_right_eq : splitChild? row17459Orientation.signs box17459_6_gram0_run0 0 0 0 5 (105052613264209) true = box17459_6_gram0_right := by decide +kernel

private theorem box17459_6_gram1_run : box17459_6_gram0_left.bind (run row17459Orientation.signs 0 0x0) = box17459_6_gram0_left :=
  run_from_zero row17459Orientation.signs 0 box17459_6_gram0_left

private def box17459_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_6_gram0_left 0 0 0 5 (67852615384988) false).map Grid.toRows)
private def box17459_6_gram1_left : Option (Grid 12) := box17459_6_gram1_leftRows.map Grid.ofRows
private theorem box17459_6_gram1_left_eq : splitChild? row17459Orientation.signs box17459_6_gram0_left 0 0 0 5 (67852615384988) false = box17459_6_gram1_left := by decide +kernel

private def box17459_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17459Orientation.signs box17459_6_gram0_left 0 0 0 5 (67852615384988) true).map Grid.toRows)
private def box17459_6_gram1_right : Option (Grid 12) := box17459_6_gram1_rightRows.map Grid.ofRows
private theorem box17459_6_gram1_right_eq : splitChild? row17459Orientation.signs box17459_6_gram0_left 0 0 0 5 (67852615384988) true = box17459_6_gram1_right := by decide +kernel

private def box17459_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520))).map Grid.toRows)
private def box17459_6_gram2_run0 : Option (Grid 12) := box17459_6_gram2_run0Rows.map Grid.ofRows
private theorem box17459_6_gram2_run0_eq : (box17459_6_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520)) = box17459_6_gram2_run0 := by decide +kernel

private theorem box17459_6_gram2_run : box17459_6_gram1_left.bind (run row17459Orientation.signs 5 0x60959053506265906520) = box17459_6_gram2_run0 :=
  box17459_6_gram2_run0_eq

def box17459_6_gram2 : Tree 12 := .close 5 0x60959053506265906520
private theorem box17459_6_gram2_checked : box17459_6_gram2.checkToFrom row17459Orientation.signs (fun _ => false) box17459_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17459_6_gram2_run (by decide +kernel)

private def box17459_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_gram1_right.bind (run row17459Orientation.signs 32 0x621060b961b8b6a7ba7476a26182b690869074b9a296745392537382976287626052b08165907650813032109265b094908392538053659021303210809590534053215051306520))).map Grid.toRows)
private def box17459_6_gram3_run0 : Option (Grid 12) := box17459_6_gram3_run0Rows.map Grid.ofRows
private theorem box17459_6_gram3_run0_eq : (box17459_6_gram1_right.bind (run row17459Orientation.signs 32 0x621060b961b8b6a7ba7476a26182b690869074b9a296745392537382976287626052b08165907650813032109265b094908392538053659021303210809590534053215051306520)) = box17459_6_gram3_run0 := by decide +kernel

private def box17459_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_gram3_run0.bind (run row17459Orientation.signs 4 0x621060b961b8b6a7))).map Grid.toRows)
private def box17459_6_gram3_run32 : Option (Grid 12) := box17459_6_gram3_run32Rows.map Grid.ofRows
private theorem box17459_6_gram3_run32_eq : (box17459_6_gram3_run0.bind (run row17459Orientation.signs 4 0x621060b961b8b6a7)) = box17459_6_gram3_run32 := by decide +kernel

private theorem box17459_6_gram3_run : box17459_6_gram1_right.bind (run row17459Orientation.signs 36 0x621060b961b8b6a7ba7476a26182b690869074b9a296745392537382976287626052b08165907650813032109265b094908392538053659021303210809590534053215051306520) = box17459_6_gram3_run32 :=
  run_from_eq row17459Orientation.signs 32 4 0x621060b961b8b6a7ba7476a26182b690869074b9a296745392537382976287626052b08165907650813032109265b094908392538053659021303210809590534053215051306520 box17459_6_gram3_run0_eq (box17459_6_gram3_run32_eq)

def box17459_6_gram3 : Tree 12 := .close 36 0x621060b961b8b6a7ba7476a26182b690869074b9a296745392537382976287626052b08165907650813032109265b094908392538053659021303210809590534053215051306520
private theorem box17459_6_gram3_checked : box17459_6_gram3.checkToFrom row17459Orientation.signs (fun _ => false) box17459_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17459_6_gram3_run (by decide +kernel)

def box17459_6_gram1 : Tree 12 := .split 0 0x0 0 5 (67852615384988) box17459_6_gram2 box17459_6_gram3
private theorem box17459_6_gram1_checked : box17459_6_gram1.checkToFrom row17459Orientation.signs (fun _ => false) box17459_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17459_6_gram1_run box17459_6_gram1_left_eq box17459_6_gram1_right_eq box17459_6_gram2_checked box17459_6_gram3_checked

private def box17459_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_gram0_right.bind (run row17459Orientation.signs 32 0xb08686b4b6a4b694b094ba84845390438091b98164a06490ba80a8604310a0869485a8b4819384539143a041903140318490b68091804310b094a094a154805340539143403143505130))).map Grid.toRows)
private def box17459_6_gram4_run0 : Option (Grid 12) := box17459_6_gram4_run0Rows.map Grid.ofRows
private theorem box17459_6_gram4_run0_eq : (box17459_6_gram0_right.bind (run row17459Orientation.signs 32 0xb08686b4b6a4b694b094ba84845390438091b98164a06490ba80a8604310a0869485a8b4819384539143a041903140318490b68091804310b094a094a154805340539143403143505130)) = box17459_6_gram4_run0 := by decide +kernel

private def box17459_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17459_6_gram4_run0.bind (run row17459Orientation.signs 5 0xb08686b4b6a4b694b094))).map Grid.toRows)
private def box17459_6_gram4_run32 : Option (Grid 12) := box17459_6_gram4_run32Rows.map Grid.ofRows
private theorem box17459_6_gram4_run32_eq : (box17459_6_gram4_run0.bind (run row17459Orientation.signs 5 0xb08686b4b6a4b694b094)) = box17459_6_gram4_run32 := by decide +kernel

private theorem box17459_6_gram4_run : box17459_6_gram0_right.bind (run row17459Orientation.signs 37 0xb08686b4b6a4b694b094ba84845390438091b98164a06490ba80a8604310a0869485a8b4819384539143a041903140318490b68091804310b094a094a154805340539143403143505130) = box17459_6_gram4_run32 :=
  run_from_eq row17459Orientation.signs 32 5 0xb08686b4b6a4b694b094ba84845390438091b98164a06490ba80a8604310a0869485a8b4819384539143a041903140318490b68091804310b094a094a154805340539143403143505130 box17459_6_gram4_run0_eq (box17459_6_gram4_run32_eq)

def box17459_6_gram4 : Tree 12 := .close 37 0xb08686b4b6a4b694b094ba84845390438091b98164a06490ba80a8604310a0869485a8b4819384539143a041903140318490b68091804310b094a094a154805340539143403143505130
private theorem box17459_6_gram4_checked : box17459_6_gram4.checkToFrom row17459Orientation.signs (fun _ => false) box17459_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box17459_6_gram4_run (by decide +kernel)

def box17459_6_gram0 : Tree 12 := .split 14 0x5098809197a5a9b49143ba42403143b9b698619442538053b382b082 0 5 (105052613264209) box17459_6_gram1 box17459_6_gram4
private theorem box17459_6_gram0_checked : box17459_6_gram0.checkToFrom row17459Orientation.signs (fun _ => false) box17459_6_start = true :=
  Tree.checkToFrom_split_eq box17459_6_gram0_run box17459_6_gram0_left_eq box17459_6_gram0_right_eq box17459_6_gram1_checked box17459_6_gram4_checked

def box17459_6 : CoherenceTree 12 := .box box17459_6_gram0

theorem box17459_6_checked : box17459_6.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17459Pattern) (s := row17459Orientation.signs) (cuts := row17459Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17459_6_gram0)
    box17459_6_start_eq box17459_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

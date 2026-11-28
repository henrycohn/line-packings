module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box23711_0_start : Option (Grid 12) := box23711_0_startRows.map Grid.ofRows
private theorem box23711_0_start_eq : (some (angleStart row23711Pattern row23711Cuts (203787883138514, 204526754952379))) = box23711_0_start := by decide +kernel

private def box23711_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_start.bind (run row23711Orientation.signs 25 0x40514321502132402130a5744253324074207432703240514321502132402130425332404321213032107385214021303210))).map Grid.toRows)
private def box23711_0_gram0_run0 : Option (Grid 12) := box23711_0_gram0_run0Rows.map Grid.ofRows
private theorem box23711_0_gram0_run0_eq : (box23711_0_start.bind (run row23711Orientation.signs 25 0x40514321502132402130a5744253324074207432703240514321502132402130425332404321213032107385214021303210)) = box23711_0_gram0_run0 := by decide +kernel

private theorem box23711_0_gram0_run : box23711_0_start.bind (run row23711Orientation.signs 25 0x40514321502132402130a5744253324074207432703240514321502132402130425332404321213032107385214021303210) = box23711_0_gram0_run0 :=
  box23711_0_gram0_run0_eq

private def box23711_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_0_gram0_run0 0 0 0 7 (151535957891309) false).map Grid.toRows)
private def box23711_0_gram0_left : Option (Grid 12) := box23711_0_gram0_leftRows.map Grid.ofRows
private theorem box23711_0_gram0_left_eq : splitChild? row23711Orientation.signs box23711_0_gram0_run0 0 0 0 7 (151535957891309) false = box23711_0_gram0_left := by decide +kernel

private def box23711_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_0_gram0_run0 0 0 0 7 (151535957891309) true).map Grid.toRows)
private def box23711_0_gram0_right : Option (Grid 12) := box23711_0_gram0_rightRows.map Grid.ofRows
private theorem box23711_0_gram0_right_eq : splitChild? row23711Orientation.signs box23711_0_gram0_run0 0 0 0 7 (151535957891309) true = box23711_0_gram0_right := by decide +kernel

private def box23711_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_gram0_left.bind (run row23711Orientation.signs 27 0xa273a243a372a281a341432173403240213074a5a875a2758275217575a4a574a1547154825342538532743243213240743021307320))).map Grid.toRows)
private def box23711_0_gram1_run0 : Option (Grid 12) := box23711_0_gram1_run0Rows.map Grid.ofRows
private theorem box23711_0_gram1_run0_eq : (box23711_0_gram0_left.bind (run row23711Orientation.signs 27 0xa273a243a372a281a341432173403240213074a5a875a2758275217575a4a574a1547154825342538532743243213240743021307320)) = box23711_0_gram1_run0 := by decide +kernel

private theorem box23711_0_gram1_run : box23711_0_gram0_left.bind (run row23711Orientation.signs 27 0xa273a243a372a281a341432173403240213074a5a875a2758275217575a4a574a1547154825342538532743243213240743021307320) = box23711_0_gram1_run0 :=
  box23711_0_gram1_run0_eq

def box23711_0_gram1 : Tree 12 := .close 27 0xa273a243a372a281a341432173403240213074a5a875a2758275217575a4a574a1547154825342538532743243213240743021307320
private theorem box23711_0_gram1_checked : box23711_0_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_0_gram1_run (by decide +kernel)

private def box23711_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_gram0_right.bind (run row23711Orientation.signs 22 0x21402130a39674a575a4a574324074206320a154425340514321502132402130425340514321502132402130))).map Grid.toRows)
private def box23711_0_gram2_run0 : Option (Grid 12) := box23711_0_gram2_run0Rows.map Grid.ofRows
private theorem box23711_0_gram2_run0_eq : (box23711_0_gram0_right.bind (run row23711Orientation.signs 22 0x21402130a39674a575a4a574324074206320a154425340514321502132402130425340514321502132402130)) = box23711_0_gram2_run0 := by decide +kernel

private theorem box23711_0_gram2_run : box23711_0_gram0_right.bind (run row23711Orientation.signs 22 0x21402130a39674a575a4a574324074206320a154425340514321502132402130425340514321502132402130) = box23711_0_gram2_run0 :=
  box23711_0_gram2_run0_eq

private def box23711_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_0_gram2_run0 0 0 1 2 (71923683308687) false).map Grid.toRows)
private def box23711_0_gram2_left : Option (Grid 12) := box23711_0_gram2_leftRows.map Grid.ofRows
private theorem box23711_0_gram2_left_eq : splitChild? row23711Orientation.signs box23711_0_gram2_run0 0 0 1 2 (71923683308687) false = box23711_0_gram2_left := by decide +kernel

private def box23711_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_0_gram2_run0 0 0 1 2 (71923683308687) true).map Grid.toRows)
private def box23711_0_gram2_right : Option (Grid 12) := box23711_0_gram2_rightRows.map Grid.ofRows
private theorem box23711_0_gram2_right_eq : splitChild? row23711Orientation.signs box23711_0_gram2_run0 0 0 1 2 (71923683308687) true = box23711_0_gram2_right := by decide +kernel

private def box23711_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021))).map Grid.toRows)
private def box23711_0_gram3_run0 : Option (Grid 12) := box23711_0_gram3_run0Rows.map Grid.ofRows
private theorem box23711_0_gram3_run0_eq : (box23711_0_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021)) = box23711_0_gram3_run0 := by decide +kernel

private theorem box23711_0_gram3_run : box23711_0_gram2_left.bind (run row23711Orientation.signs 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021) = box23711_0_gram3_run0 :=
  box23711_0_gram3_run0_eq

def box23711_0_gram3 : Tree 12 := .close 26 0x71a5a17575a4a154a543a143a3727352a341532143213240214074207120a15442532153a543a24371524051a341532143215021
private theorem box23711_0_gram3_checked : box23711_0_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_0_gram3_run (by decide +kernel)

private def box23711_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_gram2_right.bind (run row23711Orientation.signs 32 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154a543a372a243a372a243a372a243a37273214321213074204253a243a34132407120a396a154425340514321502121306320a574324074204253405143215021))).map Grid.toRows)
private def box23711_0_gram4_run0 : Option (Grid 12) := box23711_0_gram4_run0Rows.map Grid.ofRows
private theorem box23711_0_gram4_run0_eq : (box23711_0_gram2_right.bind (run row23711Orientation.signs 32 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154a543a372a243a372a243a372a243a37273214321213074204253a243a34132407120a396a154425340514321502121306320a574324074204253405143215021)) = box23711_0_gram4_run0 := by decide +kernel

private def box23711_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_0_gram4_run0.bind (run row23711Orientation.signs 12 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154))).map Grid.toRows)
private def box23711_0_gram4_run32 : Option (Grid 12) := box23711_0_gram4_run32Rows.map Grid.ofRows
private theorem box23711_0_gram4_run32_eq : (box23711_0_gram4_run0.bind (run row23711Orientation.signs 12 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154)) = box23711_0_gram4_run32 := by decide +kernel

private theorem box23711_0_gram4_run : box23711_0_gram2_right.bind (run row23711Orientation.signs 44 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154a543a372a243a372a243a372a243a37273214321213074204253a243a34132407120a396a154425340514321502121306320a574324074204253405143215021) = box23711_0_gram4_run32 :=
  run_from_eq row23711Orientation.signs 32 12 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154a543a372a243a372a243a372a243a37273214321213074204253a243a34132407120a396a154425340514321502121306320a574324074204253405143215021 box23711_0_gram4_run0_eq (box23711_0_gram4_run32_eq)

def box23711_0_gram4 : Tree 12 := .close 44 0x21a771a5a17571a4a154a543a243a132a341a37575a4a154a543a372a243a372a243a372a243a37273214321213074204253a243a34132407120a396a154425340514321502121306320a574324074204253405143215021
private theorem box23711_0_gram4_checked : box23711_0_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box23711_0_gram4_run (by decide +kernel)

def box23711_0_gram2 : Tree 12 := .split 22 0x21402130a39674a575a4a574324074206320a154425340514321502132402130425340514321502132402130 1 2 (71923683308687) box23711_0_gram3 box23711_0_gram4
private theorem box23711_0_gram2_checked : box23711_0_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_0_gram2_run box23711_0_gram2_left_eq box23711_0_gram2_right_eq box23711_0_gram3_checked box23711_0_gram4_checked

def box23711_0_gram0 : Tree 12 := .split 25 0x40514321502132402130a5744253324074207432703240514321502132402130425332404321213032107385214021303210 0 7 (151535957891309) box23711_0_gram1 box23711_0_gram2
private theorem box23711_0_gram0_checked : box23711_0_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_0_start = true :=
  Tree.checkToFrom_split_eq box23711_0_gram0_run box23711_0_gram0_left_eq box23711_0_gram0_right_eq box23711_0_gram1_checked box23711_0_gram2_checked

def box23711_0 : CoherenceTree 12 := .box box23711_0_gram0

theorem box23711_0_checked : box23711_0.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box23711_0_gram0)
    box23711_0_start_eq box23711_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box21909_0_start : Option (Grid 12) := box21909_0_startRows.map Grid.ofRows
private theorem box21909_0_start_eq : (some (angleStart row21909Pattern row21909Cuts (203787883138514, 204526754952379))) = box21909_0_start := by decide +kernel

private def box21909_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_start.bind (run row21909Orientation.signs 16 0x8271b25121303210b8538253215321303210b49673852153b741964021303210))).map Grid.toRows)
private def box21909_0_gram0_run0 : Option (Grid 12) := box21909_0_gram0_run0Rows.map Grid.ofRows
private theorem box21909_0_gram0_run0_eq : (box21909_0_start.bind (run row21909Orientation.signs 16 0x8271b25121303210b8538253215321303210b49673852153b741964021303210)) = box21909_0_gram0_run0 := by decide +kernel

private theorem box21909_0_gram0_run : box21909_0_start.bind (run row21909Orientation.signs 16 0x8271b25121303210b8538253215321303210b49673852153b741964021303210) = box21909_0_gram0_run0 :=
  box21909_0_gram0_run0_eq

private def box21909_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_0_gram0_run0 0 0 7 11 (21302690104421) false).map Grid.toRows)
private def box21909_0_gram0_left : Option (Grid 12) := box21909_0_gram0_leftRows.map Grid.ofRows
private theorem box21909_0_gram0_left_eq : splitChild? row21909Orientation.signs box21909_0_gram0_run0 0 0 7 11 (21302690104421) false = box21909_0_gram0_left := by decide +kernel

private def box21909_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_0_gram0_run0 0 0 7 11 (21302690104421) true).map Grid.toRows)
private def box21909_0_gram0_right : Option (Grid 12) := box21909_0_gram0_rightRows.map Grid.ofRows
private theorem box21909_0_gram0_right_eq : splitChild? row21909Orientation.signs box21909_0_gram0_run0 0 0 7 11 (21302690104421) true = box21909_0_gram0_right := by decide +kernel

private def box21909_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_gram0_left.bind (run row21909Orientation.signs 11 0xb8a998a3b871a3b9ba85b375b781b871b82121303210))).map Grid.toRows)
private def box21909_0_gram1_run0 : Option (Grid 12) := box21909_0_gram1_run0Rows.map Grid.ofRows
private theorem box21909_0_gram1_run0_eq : (box21909_0_gram0_left.bind (run row21909Orientation.signs 11 0xb8a998a3b871a3b9ba85b375b781b871b82121303210)) = box21909_0_gram1_run0 := by decide +kernel

private theorem box21909_0_gram1_run : box21909_0_gram0_left.bind (run row21909Orientation.signs 11 0xb8a998a3b871a3b9ba85b375b781b871b82121303210) = box21909_0_gram1_run0 :=
  box21909_0_gram1_run0_eq

def box21909_0_gram1 : Tree 12 := .close 11 0xb8a998a3b871a3b9ba85b375b781b871b82121303210
private theorem box21909_0_gram1_checked : box21909_0_gram1.checkToFrom row21909Orientation.signs (fun _ => false) box21909_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21909_0_gram1_run (by decide +kernel)

private def box21909_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_gram0_right.bind (run row21909Orientation.signs 30 0x439191b4b052b2757532b03173857532b341738575324391738575327385753250213210738521537532213032102153923021303210215321303210))).map Grid.toRows)
private def box21909_0_gram2_run0 : Option (Grid 12) := box21909_0_gram2_run0Rows.map Grid.ofRows
private theorem box21909_0_gram2_run0_eq : (box21909_0_gram0_right.bind (run row21909Orientation.signs 30 0x439191b4b052b2757532b03173857532b341738575324391738575327385753250213210738521537532213032102153923021303210215321303210)) = box21909_0_gram2_run0 := by decide +kernel

private theorem box21909_0_gram2_run : box21909_0_gram0_right.bind (run row21909Orientation.signs 30 0x439191b4b052b2757532b03173857532b341738575324391738575327385753250213210738521537532213032102153923021303210215321303210) = box21909_0_gram2_run0 :=
  box21909_0_gram2_run0_eq

private def box21909_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_0_gram2_run0 0 0 0 11 (-51408032985434) false).map Grid.toRows)
private def box21909_0_gram2_left : Option (Grid 12) := box21909_0_gram2_leftRows.map Grid.ofRows
private theorem box21909_0_gram2_left_eq : splitChild? row21909Orientation.signs box21909_0_gram2_run0 0 0 0 11 (-51408032985434) false = box21909_0_gram2_left := by decide +kernel

private def box21909_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_0_gram2_run0 0 0 0 11 (-51408032985434) true).map Grid.toRows)
private def box21909_0_gram2_right : Option (Grid 12) := box21909_0_gram2_rightRows.map Grid.ofRows
private theorem box21909_0_gram2_right_eq : splitChild? row21909Orientation.signs box21909_0_gram2_run0 0 0 0 11 (-51408032985434) true = box21909_0_gram2_right := by decide +kernel

private def box21909_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_gram2_left.bind (run row21909Orientation.signs 4 0xb940b430b410b310))).map Grid.toRows)
private def box21909_0_gram3_run0 : Option (Grid 12) := box21909_0_gram3_run0Rows.map Grid.ofRows
private theorem box21909_0_gram3_run0_eq : (box21909_0_gram2_left.bind (run row21909Orientation.signs 4 0xb940b430b410b310)) = box21909_0_gram3_run0 := by decide +kernel

private theorem box21909_0_gram3_run : box21909_0_gram2_left.bind (run row21909Orientation.signs 4 0xb940b430b410b310) = box21909_0_gram3_run0 :=
  box21909_0_gram3_run0_eq

def box21909_0_gram3 : Tree 12 := .close 4 0xb940b430b410b310
private theorem box21909_0_gram3_checked : box21909_0_gram3.checkToFrom row21909Orientation.signs (fun _ => false) box21909_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21909_0_gram3_run (by decide +kernel)

private def box21909_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_gram2_right.bind (run row21909Orientation.signs 32 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190b4603210b8a992b696b491b482532153b0528271ba2198212190b460b260321092b696b491b4b094a16482712190b46092b696b491b461b4b094b460b094b460))).map Grid.toRows)
private def box21909_0_gram4_run0 : Option (Grid 12) := box21909_0_gram4_run0Rows.map Grid.ofRows
private theorem box21909_0_gram4_run0_eq : (box21909_0_gram2_right.bind (run row21909Orientation.signs 32 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190b4603210b8a992b696b491b482532153b0528271ba2198212190b460b260321092b696b491b4b094a16482712190b46092b696b491b461b4b094b460b094b460)) = box21909_0_gram4_run0 := by decide +kernel

private def box21909_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_0_gram4_run0.bind (run row21909Orientation.signs 23 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190))).map Grid.toRows)
private def box21909_0_gram4_run32 : Option (Grid 12) := box21909_0_gram4_run32Rows.map Grid.ofRows
private theorem box21909_0_gram4_run32_eq : (box21909_0_gram4_run0.bind (run row21909Orientation.signs 23 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190)) = box21909_0_gram4_run32 := by decide +kernel

private theorem box21909_0_gram4_run : box21909_0_gram2_right.bind (run row21909Orientation.signs 55 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190b4603210b8a992b696b491b482532153b0528271ba2198212190b460b260321092b696b491b4b094a16482712190b46092b696b491b461b4b094b460b094b460) = box21909_0_gram4_run32 :=
  run_from_eq row21909Orientation.signs 32 23 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190b4603210b8a992b696b491b482532153b0528271ba2198212190b460b260321092b696b491b4b094a16482712190b46092b696b491b461b4b094b460b094b460 box21909_0_gram4_run0_eq (box21909_0_gram4_run32_eq)

def box21909_0_gram4 : Tree 12 := .close 55 0xb1909120921092b690b4b094b0529132b27196b02190b460921092b691b4b76492832153b052b281827198212190b4603210b8a992b696b491b482532153b0528271ba2198212190b460b260321092b696b491b4b094a16482712190b46092b696b491b461b4b094b460b094b460
private theorem box21909_0_gram4_checked : box21909_0_gram4.checkToFrom row21909Orientation.signs (fun _ => false) box21909_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21909_0_gram4_run (by decide +kernel)

def box21909_0_gram2 : Tree 12 := .split 30 0x439191b4b052b2757532b03173857532b341738575324391738575327385753250213210738521537532213032102153923021303210215321303210 0 11 (-51408032985434) box21909_0_gram3 box21909_0_gram4
private theorem box21909_0_gram2_checked : box21909_0_gram2.checkToFrom row21909Orientation.signs (fun _ => false) box21909_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21909_0_gram2_run box21909_0_gram2_left_eq box21909_0_gram2_right_eq box21909_0_gram3_checked box21909_0_gram4_checked

def box21909_0_gram0 : Tree 12 := .split 16 0x8271b25121303210b8538253215321303210b49673852153b741964021303210 7 11 (21302690104421) box21909_0_gram1 box21909_0_gram2
private theorem box21909_0_gram0_checked : box21909_0_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_0_start = true :=
  Tree.checkToFrom_split_eq box21909_0_gram0_run box21909_0_gram0_left_eq box21909_0_gram0_right_eq box21909_0_gram1_checked box21909_0_gram2_checked

def box21909_0 : CoherenceTree 12 := .box box21909_0_gram0

theorem box21909_0_checked : box21909_0.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box21909_0_gram0)
    box21909_0_start_eq box21909_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

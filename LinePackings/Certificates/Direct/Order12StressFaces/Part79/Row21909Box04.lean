module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21909_4_start : Option (Grid 12) := box21909_4_startRows.map Grid.ofRows
private theorem box21909_4_start_eq : (some (angleStart row21909Pattern row21909Cuts (205635062673177, 206004498580110))) = box21909_4_start := by decide +kernel

private def box21909_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_start.bind (run row21909Orientation.signs 30 0x92303210b8a9738582532153b4919831ba212130321091b4215386a2b4915371b031213032109764b85321539143a0627351b7414390964021303210))).map Grid.toRows)
private def box21909_4_gram0_run0 : Option (Grid 12) := box21909_4_gram0_run0Rows.map Grid.ofRows
private theorem box21909_4_gram0_run0_eq : (box21909_4_start.bind (run row21909Orientation.signs 30 0x92303210b8a9738582532153b4919831ba212130321091b4215386a2b4915371b031213032109764b85321539143a0627351b7414390964021303210)) = box21909_4_gram0_run0 := by decide +kernel

private theorem box21909_4_gram0_run : box21909_4_start.bind (run row21909Orientation.signs 30 0x92303210b8a9738582532153b4919831ba212130321091b4215386a2b4915371b031213032109764b85321539143a0627351b7414390964021303210) = box21909_4_gram0_run0 :=
  box21909_4_gram0_run0_eq

private def box21909_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram0_run0 0 0 7 11 (-70844705404170) false).map Grid.toRows)
private def box21909_4_gram0_left : Option (Grid 12) := box21909_4_gram0_leftRows.map Grid.ofRows
private theorem box21909_4_gram0_left_eq : splitChild? row21909Orientation.signs box21909_4_gram0_run0 0 0 7 11 (-70844705404170) false = box21909_4_gram0_left := by decide +kernel

private def box21909_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram0_run0 0 0 7 11 (-70844705404170) true).map Grid.toRows)
private def box21909_4_gram0_right : Option (Grid 12) := box21909_4_gram0_rightRows.map Grid.ofRows
private theorem box21909_4_gram0_right_eq : splitChild? row21909Orientation.signs box21909_4_gram0_run0 0 0 7 11 (-70844705404170) true = box21909_4_gram0_right := by decide +kernel

private def box21909_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram0_left.bind (run row21909Orientation.signs 4 0xb781b871b8212130))).map Grid.toRows)
private def box21909_4_gram1_run0 : Option (Grid 12) := box21909_4_gram1_run0Rows.map Grid.ofRows
private theorem box21909_4_gram1_run0_eq : (box21909_4_gram0_left.bind (run row21909Orientation.signs 4 0xb781b871b8212130)) = box21909_4_gram1_run0 := by decide +kernel

private theorem box21909_4_gram1_run : box21909_4_gram0_left.bind (run row21909Orientation.signs 4 0xb781b871b8212130) = box21909_4_gram1_run0 :=
  box21909_4_gram1_run0_eq

def box21909_4_gram1 : Tree 12 := .close 4 0xb781b871b8212130
private theorem box21909_4_gram1_checked : box21909_4_gram1.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box21909_4_gram1_run (by decide +kernel)

private def box21909_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram0_right.bind (run row21909Orientation.signs 23 0xb094a164b821b4602130321082532153b052213032102153b261502161902130321096b491b461b4b09421532130))).map Grid.toRows)
private def box21909_4_gram2_run0 : Option (Grid 12) := box21909_4_gram2_run0Rows.map Grid.ofRows
private theorem box21909_4_gram2_run0_eq : (box21909_4_gram0_right.bind (run row21909Orientation.signs 23 0xb094a164b821b4602130321082532153b052213032102153b261502161902130321096b491b461b4b09421532130)) = box21909_4_gram2_run0 := by decide +kernel

private theorem box21909_4_gram2_run : box21909_4_gram0_right.bind (run row21909Orientation.signs 23 0xb094a164b821b4602130321082532153b052213032102153b261502161902130321096b491b461b4b09421532130) = box21909_4_gram2_run0 :=
  box21909_4_gram2_run0_eq

private def box21909_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram2_run0 0 0 0 10 (12320417961018) false).map Grid.toRows)
private def box21909_4_gram2_left : Option (Grid 12) := box21909_4_gram2_leftRows.map Grid.ofRows
private theorem box21909_4_gram2_left_eq : splitChild? row21909Orientation.signs box21909_4_gram2_run0 0 0 0 10 (12320417961018) false = box21909_4_gram2_left := by decide +kernel

private def box21909_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram2_run0 0 0 0 10 (12320417961018) true).map Grid.toRows)
private def box21909_4_gram2_right : Option (Grid 12) := box21909_4_gram2_rightRows.map Grid.ofRows
private theorem box21909_4_gram2_right_eq : splitChild? row21909Orientation.signs box21909_4_gram2_run0 0 0 0 10 (12320417961018) true = box21909_4_gram2_right := by decide +kernel

private def box21909_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram2_left.bind (run row21909Orientation.signs 25 0xb1909120b0a992b6a0b596b491b4b052ba2150212190b460ba40b2a9b0a992b696b4b052b2a1ba2196a0a190b460ba409210))).map Grid.toRows)
private def box21909_4_gram3_run0 : Option (Grid 12) := box21909_4_gram3_run0Rows.map Grid.ofRows
private theorem box21909_4_gram3_run0_eq : (box21909_4_gram2_left.bind (run row21909Orientation.signs 25 0xb1909120b0a992b6a0b596b491b4b052ba2150212190b460ba40b2a9b0a992b696b4b052b2a1ba2196a0a190b460ba409210)) = box21909_4_gram3_run0 := by decide +kernel

private theorem box21909_4_gram3_run : box21909_4_gram2_left.bind (run row21909Orientation.signs 25 0xb1909120b0a992b6a0b596b491b4b052ba2150212190b460ba40b2a9b0a992b696b4b052b2a1ba2196a0a190b460ba409210) = box21909_4_gram3_run0 :=
  box21909_4_gram3_run0_eq

def box21909_4_gram3 : Tree 12 := .close 25 0xb1909120b0a992b6a0b596b491b4b052ba2150212190b460ba40b2a9b0a992b696b4b052b2a1ba2196a0a190b460ba409210
private theorem box21909_4_gram3_checked : box21909_4_gram3.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box21909_4_gram3_run (by decide +kernel)

private def box21909_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram2_right.bind (run row21909Orientation.signs 32 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b2616190b460921096b491b461b4b094b460b094b052b2616190b46096b491b4b094b460b094ba21b460a164b05284b1b261619096b491b461b4b094a732b460a340))).map Grid.toRows)
private def box21909_4_gram4_run0 : Option (Grid 12) := box21909_4_gram4_run0Rows.map Grid.ofRows
private theorem box21909_4_gram4_run0_eq : (box21909_4_gram2_right.bind (run row21909Orientation.signs 32 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b2616190b460921096b491b461b4b094b460b094b052b2616190b46096b491b4b094b460b094ba21b460a164b05284b1b261619096b491b461b4b094a732b460a340)) = box21909_4_gram4_run0 := by decide +kernel

private def box21909_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram4_run0.bind (run row21909Orientation.signs 22 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b261))).map Grid.toRows)
private def box21909_4_gram4_run32 : Option (Grid 12) := box21909_4_gram4_run32Rows.map Grid.ofRows
private theorem box21909_4_gram4_run32_eq : (box21909_4_gram4_run0.bind (run row21909Orientation.signs 22 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b261)) = box21909_4_gram4_run32 := by decide +kernel

private theorem box21909_4_gram4_run : box21909_4_gram2_right.bind (run row21909Orientation.signs 54 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b2616190b460921096b491b461b4b094b460b094b052b2616190b46096b491b4b094b460b094ba21b460a164b05284b1b261619096b491b461b4b094a732b460a340) = box21909_4_gram4_run32 :=
  run_from_eq row21909Orientation.signs 32 22 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b2616190b460921096b491b461b4b094b460b094b052b2616190b46096b491b4b094b460b094ba21b460a164b05284b1b261619096b491b461b4b094a732b460a340 box21909_4_gram4_run0_eq (box21909_4_gram4_run32_eq)

private def box21909_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram4_run32 0 0 6 8 (53708474674953) false).map Grid.toRows)
private def box21909_4_gram4_left : Option (Grid 12) := box21909_4_gram4_leftRows.map Grid.ofRows
private theorem box21909_4_gram4_left_eq : splitChild? row21909Orientation.signs box21909_4_gram4_run32 0 0 6 8 (53708474674953) false = box21909_4_gram4_left := by decide +kernel

private def box21909_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_4_gram4_run32 0 0 6 8 (53708474674953) true).map Grid.toRows)
private def box21909_4_gram4_right : Option (Grid 12) := box21909_4_gram4_rightRows.map Grid.ofRows
private theorem box21909_4_gram4_right_eq : splitChild? row21909Orientation.signs box21909_4_gram4_run32 0 0 6 8 (53708474674953) true = box21909_4_gram4_right := by decide +kernel

private def box21909_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram4_left.bind (run row21909Orientation.signs 32 0xb190912092b690b6b09496749762b05276919781b2818271986196b02190b46092b682b5b893b352b05296819861b8216190b2a992b682a696b496819861b460))).map Grid.toRows)
private def box21909_4_gram5_run0 : Option (Grid 12) := box21909_4_gram5_run0Rows.map Grid.ofRows
private theorem box21909_4_gram5_run0_eq : (box21909_4_gram4_left.bind (run row21909Orientation.signs 32 0xb190912092b690b6b09496749762b05276919781b2818271986196b02190b46092b682b5b893b352b05296819861b8216190b2a992b682a696b496819861b460)) = box21909_4_gram5_run0 := by decide +kernel

private theorem box21909_4_gram5_run : box21909_4_gram4_left.bind (run row21909Orientation.signs 32 0xb190912092b690b6b09496749762b05276919781b2818271986196b02190b46092b682b5b893b352b05296819861b8216190b2a992b682a696b496819861b460) = box21909_4_gram5_run0 :=
  box21909_4_gram5_run0_eq

def box21909_4_gram5 : Tree 12 := .close 32 0xb190912092b690b6b09496749762b05276919781b2818271986196b02190b46092b682b5b893b352b05296819861b8216190b2a992b682a696b496819861b460
private theorem box21909_4_gram5_checked : box21909_4_gram5.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21909_4_gram5_run (by decide +kernel)

private def box21909_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram4_right.bind (run row21909Orientation.signs 32 0xb190912092b69674b052b29197819871976196b076a892b691b461b4b09486749783b05284b176919871976196b0b460b2a992b684a6867497837653b05298719761b2a992b684a66385b26596b46581b460))).map Grid.toRows)
private def box21909_4_gram6_run0 : Option (Grid 12) := box21909_4_gram6_run0Rows.map Grid.ofRows
private theorem box21909_4_gram6_run0_eq : (box21909_4_gram4_right.bind (run row21909Orientation.signs 32 0xb190912092b69674b052b29197819871976196b076a892b691b461b4b09486749783b05284b176919871976196b0b460b2a992b684a6867497837653b05298719761b2a992b684a66385b26596b46581b460)) = box21909_4_gram6_run0 := by decide +kernel

private def box21909_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_4_gram6_run0.bind (run row21909Orientation.signs 9 0xb190912092b69674b052b291978198719761))).map Grid.toRows)
private def box21909_4_gram6_run32 : Option (Grid 12) := box21909_4_gram6_run32Rows.map Grid.ofRows
private theorem box21909_4_gram6_run32_eq : (box21909_4_gram6_run0.bind (run row21909Orientation.signs 9 0xb190912092b69674b052b291978198719761)) = box21909_4_gram6_run32 := by decide +kernel

private theorem box21909_4_gram6_run : box21909_4_gram4_right.bind (run row21909Orientation.signs 41 0xb190912092b69674b052b29197819871976196b076a892b691b461b4b09486749783b05284b176919871976196b0b460b2a992b684a6867497837653b05298719761b2a992b684a66385b26596b46581b460) = box21909_4_gram6_run32 :=
  run_from_eq row21909Orientation.signs 32 9 0xb190912092b69674b052b29197819871976196b076a892b691b461b4b09486749783b05284b176919871976196b0b460b2a992b684a6867497837653b05298719761b2a992b684a66385b26596b46581b460 box21909_4_gram6_run0_eq (box21909_4_gram6_run32_eq)

def box21909_4_gram6 : Tree 12 := .close 41 0xb190912092b69674b052b29197819871976196b076a892b691b461b4b09486749783b05284b176919871976196b0b460b2a992b684a6867497837653b05298719761b2a992b684a66385b26596b46581b460
private theorem box21909_4_gram6_checked : box21909_4_gram6.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21909_4_gram6_run (by decide +kernel)

def box21909_4_gram4 : Tree 12 := .split 54 0x86726372b052b391b261619091b4b094b46096b4b0949783b052b2616190b46096b491b4b094b0528691b2616190b460921096b491b461b4b094b460b094b052b2616190b46096b491b4b094b460b094ba21b460a164b05284b1b261619096b491b461b4b094a732b460a340 6 8 (53708474674953) box21909_4_gram5 box21909_4_gram6
private theorem box21909_4_gram4_checked : box21909_4_gram4.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box21909_4_gram4_run box21909_4_gram4_left_eq box21909_4_gram4_right_eq box21909_4_gram5_checked box21909_4_gram6_checked

def box21909_4_gram2 : Tree 12 := .split 23 0xb094a164b821b4602130321082532153b052213032102153b261502161902130321096b491b461b4b09421532130 0 10 (12320417961018) box21909_4_gram3 box21909_4_gram4
private theorem box21909_4_gram2_checked : box21909_4_gram2.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21909_4_gram2_run box21909_4_gram2_left_eq box21909_4_gram2_right_eq box21909_4_gram3_checked box21909_4_gram4_checked

def box21909_4_gram0 : Tree 12 := .split 30 0x92303210b8a9738582532153b4919831ba212130321091b4215386a2b4915371b031213032109764b85321539143a0627351b7414390964021303210 7 11 (-70844705404170) box21909_4_gram1 box21909_4_gram2
private theorem box21909_4_gram0_checked : box21909_4_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_4_start = true :=
  Tree.checkToFrom_split_eq box21909_4_gram0_run box21909_4_gram0_left_eq box21909_4_gram0_right_eq box21909_4_gram1_checked box21909_4_gram2_checked

def box21909_4 : CoherenceTree 12 := .box box21909_4_gram0

theorem box21909_4_checked : box21909_4.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21909_4_gram0)
    box21909_4_start_eq box21909_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11980_6_start : Option (Grid 12) := box11980_6_startRows.map Grid.ofRows
private theorem box11980_6_start_eq : (some (angleStart row11980Pattern row11980Cuts (206004498580110, 206373934487043))) = box11980_6_start := by decide +kernel

private def box11980_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_6_start.bind (run row11980Orientation.signs 32 0x82a681639672b37291727632a2719271a721213061a792b63276a194b263b372917276326170213092b6a976b2763276b263b372617276327032213096b7a7b63276b263b3727632613092b7327660727632603240313270))).map Grid.toRows)
private def box11980_6_gram0_run0 : Option (Grid 12) := box11980_6_gram0_run0Rows.map Grid.ofRows
private theorem box11980_6_gram0_run0_eq : (box11980_6_start.bind (run row11980Orientation.signs 32 0x82a681639672b37291727632a2719271a721213061a792b63276a194b263b372917276326170213092b6a976b2763276b263b372617276327032213096b7a7b63276b263b3727632613092b7327660727632603240313270)) = box11980_6_gram0_run0 := by decide +kernel

private def box11980_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_6_gram0_run0.bind (run row11980Orientation.signs 12 0x82a681639672b37291727632a2719271a721213061a792b6))).map Grid.toRows)
private def box11980_6_gram0_run32 : Option (Grid 12) := box11980_6_gram0_run32Rows.map Grid.ofRows
private theorem box11980_6_gram0_run32_eq : (box11980_6_gram0_run0.bind (run row11980Orientation.signs 12 0x82a681639672b37291727632a2719271a721213061a792b6)) = box11980_6_gram0_run32 := by decide +kernel

private theorem box11980_6_gram0_run : box11980_6_start.bind (run row11980Orientation.signs 44 0x82a681639672b37291727632a2719271a721213061a792b63276a194b263b372917276326170213092b6a976b2763276b263b372617276327032213096b7a7b63276b263b3727632613092b7327660727632603240313270) = box11980_6_gram0_run32 :=
  run_from_eq row11980Orientation.signs 32 12 0x82a681639672b37291727632a2719271a721213061a792b63276a194b263b372917276326170213092b6a976b2763276b263b372617276327032213096b7a7b63276b263b3727632613092b7327660727632603240313270 box11980_6_gram0_run0_eq (box11980_6_gram0_run32_eq)

private def box11980_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_6_gram0_run32 0 0 8 11 (-112882602943670) false).map Grid.toRows)
private def box11980_6_gram0_left : Option (Grid 12) := box11980_6_gram0_leftRows.map Grid.ofRows
private theorem box11980_6_gram0_left_eq : splitChild? row11980Orientation.signs box11980_6_gram0_run32 0 0 8 11 (-112882602943670) false = box11980_6_gram0_left := by decide +kernel

private def box11980_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_6_gram0_run32 0 0 8 11 (-112882602943670) true).map Grid.toRows)
private def box11980_6_gram0_right : Option (Grid 12) := box11980_6_gram0_rightRows.map Grid.ofRows
private theorem box11980_6_gram0_right_eq : splitChild? row11980Orientation.signs box11980_6_gram0_run32 0 0 8 11 (-112882602943670) true = box11980_6_gram0_right := by decide +kernel

private def box11980_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_6_gram0_left.bind (run row11980Orientation.signs 18 0x91a49174a18391728172748074ba87b984b9a7b8a3b8b4a8a3b792b682b6b386b2868732))).map Grid.toRows)
private def box11980_6_gram1_run0 : Option (Grid 12) := box11980_6_gram1_run0Rows.map Grid.ofRows
private theorem box11980_6_gram1_run0_eq : (box11980_6_gram0_left.bind (run row11980Orientation.signs 18 0x91a49174a18391728172748074ba87b984b9a7b8a3b8b4a8a3b792b682b6b386b2868732)) = box11980_6_gram1_run0 := by decide +kernel

private theorem box11980_6_gram1_run : box11980_6_gram0_left.bind (run row11980Orientation.signs 18 0x91a49174a18391728172748074ba87b984b9a7b8a3b8b4a8a3b792b682b6b386b2868732) = box11980_6_gram1_run0 :=
  box11980_6_gram1_run0_eq

def box11980_6_gram1 : Tree 12 := .close 18 0x91a49174a18391728172748074ba87b984b9a7b8a3b8b4a8a3b792b682b6b386b2868732
private theorem box11980_6_gram1_checked : box11980_6_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_6_gram1_run (by decide +kernel)

private def box11980_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_6_gram0_right.bind (run row11980Orientation.signs 32 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b3763276a1949172763276a1a7212130619861a792b681a6a976b276327676a1a271a721619861a781a6a1949172a271a72161a792b6a976a19496b8a3b8a976a721))).map Grid.toRows)
private def box11980_6_gram2_run0 : Option (Grid 12) := box11980_6_gram2_run0Rows.map Grid.ofRows
private theorem box11980_6_gram2_run0_eq : (box11980_6_gram0_right.bind (run row11980Orientation.signs 32 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b3763276a1949172763276a1a7212130619861a792b681a6a976b276327676a1a271a721619861a781a6a1949172a271a72161a792b6a976a19496b8a3b8a976a721)) = box11980_6_gram2_run0 := by decide +kernel

private def box11980_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_6_gram2_run0.bind (run row11980Orientation.signs 15 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b376))).map Grid.toRows)
private def box11980_6_gram2_run32 : Option (Grid 12) := box11980_6_gram2_run32Rows.map Grid.ofRows
private theorem box11980_6_gram2_run32_eq : (box11980_6_gram2_run0.bind (run row11980Orientation.signs 15 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b376)) = box11980_6_gram2_run32 := by decide +kernel

private theorem box11980_6_gram2_run : box11980_6_gram0_right.bind (run row11980Orientation.signs 47 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b3763276a1949172763276a1a7212130619861a792b681a6a976b276327676a1a271a721619861a781a6a1949172a271a72161a792b6a976a19496b8a3b8a976a721) = box11980_6_gram2_run32 :=
  run_from_eq row11980Orientation.signs 32 15 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b3763276a1949172763276a1a7212130619861a792b681a6a976b276327676a1a271a721619861a781a6a1949172a271a72161a792b6a976a19496b8a3b8a976a721 box11980_6_gram2_run0_eq (box11980_6_gram2_run32_eq)

def box11980_6_gram2 : Tree 12 := .close 47 0xa63161a8a3b781a6b376a19461a3763276a16198a3b761a781a6a976b3763276a1949172763276a1a7212130619861a792b681a6a976b276327676a1a271a721619861a781a6a1949172a271a72161a792b6a976a19496b8a3b8a976a721
private theorem box11980_6_gram2_checked : box11980_6_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11980_6_gram2_run (by decide +kernel)

def box11980_6_gram0 : Tree 12 := .split 44 0x82a681639672b37291727632a2719271a721213061a792b63276a194b263b372917276326170213092b6a976b2763276b263b372617276327032213096b7a7b63276b263b3727632613092b7327660727632603240313270 8 11 (-112882602943670) box11980_6_gram1 box11980_6_gram2
private theorem box11980_6_gram0_checked : box11980_6_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_6_start = true :=
  Tree.checkToFrom_split_eq box11980_6_gram0_run box11980_6_gram0_left_eq box11980_6_gram0_right_eq box11980_6_gram1_checked box11980_6_gram2_checked

def box11980_6 : CoherenceTree 12 := .box box11980_6_gram0

theorem box11980_6_checked : box11980_6.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11980_6_gram0)
    box11980_6_start_eq box11980_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

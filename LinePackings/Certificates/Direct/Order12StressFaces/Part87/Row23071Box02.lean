module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23071_2_start : Option (Grid 12) := box23071_2_startRows.map Grid.ofRows
private theorem box23071_2_start_eq : (some (angleStart row23071Pattern row23071Cuts (206004498580110, 206373934487043))) = box23071_2_start := by decide +kernel

private def box23071_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_start.bind (run row23071Orientation.signs 32 0x73b861842153a13021303210b4a5b3752153a072546242812130321082a742a67185a273a2532153423121307120321042a67385438561a46584a154215354812130321086b7a5b785b7a587b275a0647064215376a2a0626490))).map Grid.toRows)
private def box23071_2_gram0_run0 : Option (Grid 12) := box23071_2_gram0_run0Rows.map Grid.ofRows
private theorem box23071_2_gram0_run0_eq : (box23071_2_start.bind (run row23071Orientation.signs 32 0x73b861842153a13021303210b4a5b3752153a072546242812130321082a742a67185a273a2532153423121307120321042a67385438561a46584a154215354812130321086b7a5b785b7a587b275a0647064215376a2a0626490)) = box23071_2_gram0_run0 := by decide +kernel

private def box23071_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_gram0_run0.bind (run row23071Orientation.signs 13 0x73b861842153a13021303210b4a5b3752153a072546242812130))).map Grid.toRows)
private def box23071_2_gram0_run32 : Option (Grid 12) := box23071_2_gram0_run32Rows.map Grid.ofRows
private theorem box23071_2_gram0_run32_eq : (box23071_2_gram0_run0.bind (run row23071Orientation.signs 13 0x73b861842153a13021303210b4a5b3752153a072546242812130)) = box23071_2_gram0_run32 := by decide +kernel

private theorem box23071_2_gram0_run : box23071_2_start.bind (run row23071Orientation.signs 45 0x73b861842153a13021303210b4a5b3752153a072546242812130321082a742a67185a273a2532153423121307120321042a67385438561a46584a154215354812130321086b7a5b785b7a587b275a0647064215376a2a0626490) = box23071_2_gram0_run32 :=
  run_from_eq row23071Orientation.signs 32 13 0x73b861842153a13021303210b4a5b3752153a072546242812130321082a742a67185a273a2532153423121307120321042a67385438561a46584a154215354812130321086b7a5b785b7a587b275a0647064215376a2a0626490 box23071_2_gram0_run0_eq (box23071_2_gram0_run32_eq)

private def box23071_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_2_gram0_run32 0 0 2 11 (97793276694066) false).map Grid.toRows)
private def box23071_2_gram0_left : Option (Grid 12) := box23071_2_gram0_leftRows.map Grid.ofRows
private theorem box23071_2_gram0_left_eq : splitChild? row23071Orientation.signs box23071_2_gram0_run32 0 0 2 11 (97793276694066) false = box23071_2_gram0_left := by decide +kernel

private def box23071_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_2_gram0_run32 0 0 2 11 (97793276694066) true).map Grid.toRows)
private def box23071_2_gram0_right : Option (Grid 12) := box23071_2_gram0_rightRows.map Grid.ofRows
private theorem box23071_2_gram0_right_eq : splitChild? row23071Orientation.signs box23071_2_gram0_run32 0 0 2 11 (97793276694066) true = box23071_2_gram0_right := by decide +kernel

private def box23071_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_gram0_left.bind (run row23071Orientation.signs 32 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7b287a28742a67185b17571a46184a16474b2b4a261a27532a1322130321082ba73b886b7a2b7b4a782a742a676b57485a164a273215365b2b372615221303210))).map Grid.toRows)
private def box23071_2_gram1_run0 : Option (Grid 12) := box23071_2_gram1_run0Rows.map Grid.ofRows
private theorem box23071_2_gram1_run0_eq : (box23071_2_gram0_left.bind (run row23071Orientation.signs 32 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7b287a28742a67185b17571a46184a16474b2b4a261a27532a1322130321082ba73b886b7a2b7b4a782a742a676b57485a164a273215365b2b372615221303210)) = box23071_2_gram1_run0 := by decide +kernel

private def box23071_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_gram1_run0.bind (run row23071Orientation.signs 17 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7))).map Grid.toRows)
private def box23071_2_gram1_run32 : Option (Grid 12) := box23071_2_gram1_run32Rows.map Grid.ofRows
private theorem box23071_2_gram1_run32_eq : (box23071_2_gram1_run0.bind (run row23071Orientation.signs 17 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7)) = box23071_2_gram1_run32 := by decide +kernel

private theorem box23071_2_gram1_run : box23071_2_gram0_left.bind (run row23071Orientation.signs 49 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7b287a28742a67185b17571a46184a16474b2b4a261a27532a1322130321082ba73b886b7a2b7b4a782a742a676b57485a164a273215365b2b372615221303210) = box23071_2_gram1_run32 :=
  run_from_eq row23071Orientation.signs 32 17 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7b287a28742a67185b17571a46184a16474b2b4a261a27532a1322130321082ba73b886b7a2b7b4a782a742a676b57485a164a273215365b2b372615221303210 box23071_2_gram1_run0_eq (box23071_2_gram1_run32_eq)

def box23071_2_gram1 : Tree 12 := .close 49 0x21b5b264b164b4a264a2b1a261a2b462a14242812130321082bab2a8a2b721b782a7b287a28742a67185b17571a46184a16474b2b4a261a27532a1322130321082ba73b886b7a2b7b4a782a742a676b57485a164a273215365b2b372615221303210
private theorem box23071_2_gram1_checked : box23071_2_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23071_2_gram1_run (by decide +kernel)

private def box23071_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_gram0_right.bind (run row23071Orientation.signs 32 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462764274ba74b542b5b475b17565a471a4a164b46254626152a132428150212130321074ba2184b46242812130321082b7b4a742a6a2b574858253215321303210))).map Grid.toRows)
private def box23071_2_gram2_run0 : Option (Grid 12) := box23071_2_gram2_run0Rows.map Grid.ofRows
private theorem box23071_2_gram2_run0_eq : (box23071_2_gram0_right.bind (run row23071Orientation.signs 32 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462764274ba74b542b5b475b17565a471a4a164b46254626152a132428150212130321074ba2184b46242812130321082b7b4a742a6a2b574858253215321303210)) = box23071_2_gram2_run0 := by decide +kernel

private def box23071_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_2_gram2_run0.bind (run row23071Orientation.signs 31 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462))).map Grid.toRows)
private def box23071_2_gram2_run32 : Option (Grid 12) := box23071_2_gram2_run32Rows.map Grid.ofRows
private theorem box23071_2_gram2_run32_eq : (box23071_2_gram2_run0.bind (run row23071Orientation.signs 31 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462)) = box23071_2_gram2_run32 := by decide +kernel

private theorem box23071_2_gram2_run : box23071_2_gram0_right.bind (run row23071Orientation.signs 63 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462764274ba74b542b5b475b17565a471a4a164b46254626152a132428150212130321074ba2184b46242812130321082b7b4a742a6a2b574858253215321303210) = box23071_2_gram2_run32 :=
  run_from_eq row23071Orientation.signs 32 31 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462764274ba74b542b5b475b17565a471a4a164b46254626152a132428150212130321074ba2184b46242812130321082b7b4a742a6a2b574858253215321303210 box23071_2_gram2_run0_eq (box23071_2_gram2_run32_eq)

def box23071_2_gram2 : Tree 12 := .close 63 0xb2646472b46276b1b26164902130321074ba71b861b742b642b5b475b175617571b461a4b184b4626052764274ba65b7a18774b542b5b475b17571b4b462764274ba74b542b5b475b17565a471a4a164b46254626152a132428150212130321074ba2184b46242812130321082b7b4a742a6a2b574858253215321303210
private theorem box23071_2_gram2_checked : box23071_2_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box23071_2_gram2_run (by decide +kernel)

def box23071_2_gram0 : Tree 12 := .split 45 0x73b861842153a13021303210b4a5b3752153a072546242812130321082a742a67185a273a2532153423121307120321042a67385438561a46584a154215354812130321086b7a5b785b7a587b275a0647064215376a2a0626490 2 11 (97793276694066) box23071_2_gram1 box23071_2_gram2
private theorem box23071_2_gram0_checked : box23071_2_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_2_start = true :=
  Tree.checkToFrom_split_eq box23071_2_gram0_run box23071_2_gram0_left_eq box23071_2_gram0_right_eq box23071_2_gram1_checked box23071_2_gram2_checked

def box23071_2 : CoherenceTree 12 := .box box23071_2_gram0

theorem box23071_2_checked : box23071_2.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23071_2_gram0)
    box23071_2_start_eq box23071_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

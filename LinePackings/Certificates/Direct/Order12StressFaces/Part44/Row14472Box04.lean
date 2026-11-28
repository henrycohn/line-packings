module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box14472_4_start : Option (Grid 12) := box14472_4_startRows.map Grid.ofRows
private theorem box14472_4_start_eq : (some (angleStart row14472Pattern row14472Cuts (206373934487043, 206743370393976))) = box14472_4_start := by decide +kernel

private def box14472_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_start.bind (run row14472Orientation.signs 6 0x321021303210a09321303210))).map Grid.toRows)
private def box14472_4_gram0_run0 : Option (Grid 12) := box14472_4_gram0_run0Rows.map Grid.ofRows
private theorem box14472_4_gram0_run0_eq : (box14472_4_start.bind (run row14472Orientation.signs 6 0x321021303210a09321303210)) = box14472_4_gram0_run0 := by decide +kernel

private theorem box14472_4_gram0_run : box14472_4_start.bind (run row14472Orientation.signs 6 0x321021303210a09321303210) = box14472_4_gram0_run0 :=
  box14472_4_gram0_run0_eq

private def box14472_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_4_gram0_run0 0 0 3 4 (80635418258400) false).map Grid.toRows)
private def box14472_4_gram0_left : Option (Grid 12) := box14472_4_gram0_leftRows.map Grid.ofRows
private theorem box14472_4_gram0_left_eq : splitChild? row14472Orientation.signs box14472_4_gram0_run0 0 0 3 4 (80635418258400) false = box14472_4_gram0_left := by decide +kernel

private def box14472_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_4_gram0_run0 0 0 3 4 (80635418258400) true).map Grid.toRows)
private def box14472_4_gram0_right : Option (Grid 12) := box14472_4_gram0_rightRows.map Grid.ofRows
private theorem box14472_4_gram0_right_eq : splitChild? row14472Orientation.signs box14472_4_gram0_run0 0 0 3 4 (80635418258400) true = box14472_4_gram0_right := by decide +kernel

private def box14472_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram0_left.bind (run row14472Orientation.signs 32 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193a8439143867164806140a094608486718490648061406120421060848043438140818671a2318490612086a9a19461a38193a84391439043804343814081a341))).map Grid.toRows)
private def box14472_4_gram1_run0 : Option (Grid 12) := box14472_4_gram1_run0Rows.map Grid.ofRows
private theorem box14472_4_gram1_run0_eq : (box14472_4_gram0_left.bind (run row14472Orientation.signs 32 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193a8439143867164806140a094608486718490648061406120421060848043438140818671a2318490612086a9a19461a38193a84391439043804343814081a341)) = box14472_4_gram1_run0 := by decide +kernel

private def box14472_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram1_run0.bind (run row14472Orientation.signs 24 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193))).map Grid.toRows)
private def box14472_4_gram1_run32 : Option (Grid 12) := box14472_4_gram1_run32Rows.map Grid.ofRows
private theorem box14472_4_gram1_run32_eq : (box14472_4_gram1_run0.bind (run row14472Orientation.signs 24 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193)) = box14472_4_gram1_run32 := by decide +kernel

private theorem box14472_4_gram1_run : box14472_4_gram0_left.bind (run row14472Orientation.signs 56 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193a8439143867164806140a094608486718490648061406120421060848043438140818671a2318490612086a9a19461a38193a84391439043804343814081a341) = box14472_4_gram1_run32 :=
  run_from_eq row14472Orientation.signs 32 24 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193a8439143867164806140a094608486718490648061406120421060848043438140818671a2318490612086a9a19461a38193a84391439043804343814081a341 box14472_4_gram1_run0_eq (box14472_4_gram1_run32_eq)

def box14472_4_gram1 : Tree 12 := .close 56 0xa062a231324042a6648064a996a4608486738043648064a996a463a44381408186716480614086a964a996a460848193a8439143867164806140a094608486718490648061406120421060848043438140818671a2318490612086a9a19461a38193a84391439043804343814081a341
private theorem box14472_4_gram1_checked : box14472_4_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box14472_4_gram1_run (by decide +kernel)

private def box14472_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a394a19461a381939143804340814310a394a1948193a843914380434081849043108193914380434081849043104081819391438043849043104081849080434081849043104081))).map Grid.toRows)
private def box14472_4_gram2_run0 : Option (Grid 12) := box14472_4_gram2_run0Rows.map Grid.ofRows
private theorem box14472_4_gram2_run0_eq : (box14472_4_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a394a19461a381939143804340814310a394a1948193a843914380434081849043108193914380434081849043104081819391438043849043104081849080434081849043104081)) = box14472_4_gram2_run0 := by decide +kernel

private def box14472_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram2_run0.bind (run row14472Orientation.signs 5 0x86a9a394a19461a38193))).map Grid.toRows)
private def box14472_4_gram2_run32 : Option (Grid 12) := box14472_4_gram2_run32Rows.map Grid.ofRows
private theorem box14472_4_gram2_run32_eq : (box14472_4_gram2_run0.bind (run row14472Orientation.signs 5 0x86a9a394a19461a38193)) = box14472_4_gram2_run32 := by decide +kernel

private theorem box14472_4_gram2_run : box14472_4_gram0_right.bind (run row14472Orientation.signs 37 0x86a9a394a19461a381939143804340814310a394a1948193a843914380434081849043108193914380434081849043104081819391438043849043104081849080434081849043104081) = box14472_4_gram2_run32 :=
  run_from_eq row14472Orientation.signs 32 5 0x86a9a394a19461a381939143804340814310a394a1948193a843914380434081849043108193914380434081849043104081819391438043849043104081849080434081849043104081 box14472_4_gram2_run0_eq (box14472_4_gram2_run32_eq)

private def box14472_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_4_gram2_run32 0 0 7 9 (47127771882890) false).map Grid.toRows)
private def box14472_4_gram2_left : Option (Grid 12) := box14472_4_gram2_leftRows.map Grid.ofRows
private theorem box14472_4_gram2_left_eq : splitChild? row14472Orientation.signs box14472_4_gram2_run32 0 0 7 9 (47127771882890) false = box14472_4_gram2_left := by decide +kernel

private def box14472_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_4_gram2_run32 0 0 7 9 (47127771882890) true).map Grid.toRows)
private def box14472_4_gram2_right : Option (Grid 12) := box14472_4_gram2_rightRows.map Grid.ofRows
private theorem box14472_4_gram2_right_eq : splitChild? row14472Orientation.signs box14472_4_gram2_run32 0 0 7 9 (47127771882890) true = box14472_4_gram2_right := by decide +kernel

private def box14472_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram2_left.bind (run row14472Orientation.signs 19 0xa0766084a7838073a890a076a0946084a79387937093a843804340818671a731849061204310))).map Grid.toRows)
private def box14472_4_gram3_run0 : Option (Grid 12) := box14472_4_gram3_run0Rows.map Grid.ofRows
private theorem box14472_4_gram3_run0_eq : (box14472_4_gram2_left.bind (run row14472Orientation.signs 19 0xa0766084a7838073a890a076a0946084a79387937093a843804340818671a731849061204310)) = box14472_4_gram3_run0 := by decide +kernel

private theorem box14472_4_gram3_run : box14472_4_gram2_left.bind (run row14472Orientation.signs 19 0xa0766084a7838073a890a076a0946084a79387937093a843804340818671a731849061204310) = box14472_4_gram3_run0 :=
  box14472_4_gram3_run0_eq

def box14472_4_gram3 : Tree 12 := .close 19 0xa0766084a7838073a890a076a0946084a79387937093a843804340818671a731849061204310
private theorem box14472_4_gram3_checked : box14472_4_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box14472_4_gram3_run (by decide +kernel)

private def box14472_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_4_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793))).map Grid.toRows)
private def box14472_4_gram4_run0 : Option (Grid 12) := box14472_4_gram4_run0Rows.map Grid.ofRows
private theorem box14472_4_gram4_run0_eq : (box14472_4_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793)) = box14472_4_gram4_run0 := by decide +kernel

private theorem box14472_4_gram4_run : box14472_4_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793) = box14472_4_gram4_run0 :=
  box14472_4_gram4_run0_eq

def box14472_4_gram4 : Tree 12 := .close 12 0xa062a2313240421042a6a0946084a231648086b7b6978793
private theorem box14472_4_gram4_checked : box14472_4_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box14472_4_gram4_run (by decide +kernel)

def box14472_4_gram2 : Tree 12 := .split 37 0x86a9a394a19461a381939143804340814310a394a1948193a843914380434081849043108193914380434081849043104081819391438043849043104081849080434081849043104081 7 9 (47127771882890) box14472_4_gram3 box14472_4_gram4
private theorem box14472_4_gram2_checked : box14472_4_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_4_gram2_run box14472_4_gram2_left_eq box14472_4_gram2_right_eq box14472_4_gram3_checked box14472_4_gram4_checked

def box14472_4_gram0 : Tree 12 := .split 6 0x321021303210a09321303210 3 4 (80635418258400) box14472_4_gram1 box14472_4_gram2
private theorem box14472_4_gram0_checked : box14472_4_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_4_start = true :=
  Tree.checkToFrom_split_eq box14472_4_gram0_run box14472_4_gram0_left_eq box14472_4_gram0_right_eq box14472_4_gram1_checked box14472_4_gram2_checked

def box14472_4 : CoherenceTree 12 := .box box14472_4_gram0

theorem box14472_4_checked : box14472_4.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box14472_4_gram0)
    box14472_4_start_eq box14472_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

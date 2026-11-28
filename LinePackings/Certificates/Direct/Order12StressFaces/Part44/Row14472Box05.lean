module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box14472_5_start : Option (Grid 12) := box14472_5_startRows.map Grid.ofRows
private theorem box14472_5_start_eq : (some (angleStart row14472Pattern row14472Cuts (206743370393976, 207112806300908))) = box14472_5_start := by decide +kernel

private def box14472_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210))).map Grid.toRows)
private def box14472_5_gram0_run0 : Option (Grid 12) := box14472_5_gram0_run0Rows.map Grid.ofRows
private theorem box14472_5_gram0_run0_eq : (box14472_5_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210)) = box14472_5_gram0_run0 := by decide +kernel

private theorem box14472_5_gram0_run : box14472_5_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210) = box14472_5_gram0_run0 :=
  box14472_5_gram0_run0_eq

private def box14472_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram0_run0 0 0 3 4 (81574015623329) false).map Grid.toRows)
private def box14472_5_gram0_left : Option (Grid 12) := box14472_5_gram0_leftRows.map Grid.ofRows
private theorem box14472_5_gram0_left_eq : splitChild? row14472Orientation.signs box14472_5_gram0_run0 0 0 3 4 (81574015623329) false = box14472_5_gram0_left := by decide +kernel

private def box14472_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram0_run0 0 0 3 4 (81574015623329) true).map Grid.toRows)
private def box14472_5_gram0_right : Option (Grid 12) := box14472_5_gram0_rightRows.map Grid.ofRows
private theorem box14472_5_gram0_right_eq : splitChild? row14472Orientation.signs box14472_5_gram0_run0 0 0 3 4 (81574015623329) true = box14472_5_gram0_right := by decide +kernel

private def box14472_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram0_left.bind (run row14472Orientation.signs 32 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a8439143867164806140612086a96084804343814081867184906480614060848193a8439143904380434381408186718490612086a98193a8439143904380434381408161a3a341))).map Grid.toRows)
private def box14472_5_gram1_run0 : Option (Grid 12) := box14472_5_gram1_run0Rows.map Grid.ofRows
private theorem box14472_5_gram1_run0_eq : (box14472_5_gram0_left.bind (run row14472Orientation.signs 32 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a8439143867164806140612086a96084804343814081867184906480614060848193a8439143904380434381408186718490612086a98193a8439143904380434381408161a3a341)) = box14472_5_gram1_run0 := by decide +kernel

private def box14472_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram1_run0.bind (run row14472Orientation.signs 32 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a843914386716480))).map Grid.toRows)
private def box14472_5_gram1_run32 : Option (Grid 12) := box14472_5_gram1_run32Rows.map Grid.ofRows
private theorem box14472_5_gram1_run32_eq : (box14472_5_gram1_run0.bind (run row14472Orientation.signs 32 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a843914386716480)) = box14472_5_gram1_run32 := by decide +kernel

private def box14472_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram1_run32.bind (run row14472Orientation.signs 20 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a4))).map Grid.toRows)
private def box14472_5_gram1_run64 : Option (Grid 12) := box14472_5_gram1_run64Rows.map Grid.ofRows
private theorem box14472_5_gram1_run64_eq : (box14472_5_gram1_run32.bind (run row14472Orientation.signs 20 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a4)) = box14472_5_gram1_run64 := by decide +kernel

private theorem box14472_5_gram1_run : box14472_5_gram0_left.bind (run row14472Orientation.signs 84 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a8439143867164806140612086a96084804343814081867184906480614060848193a8439143904380434381408186718490612086a98193a8439143904380434381408161a3a341) = box14472_5_gram1_run64 :=
  run_from_eq row14472Orientation.signs 32 52 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a8439143867164806140612086a96084804343814081867184906480614060848193a8439143904380434381408186718490612086a98193a8439143904380434381408161a3a341 box14472_5_gram1_run0_eq (run_from_eq row14472Orientation.signs 32 20 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a843914386716480 box14472_5_gram1_run32_eq (box14472_5_gram1_run64_eq))

private def box14472_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram1_run64 0 0 7 9 (48130245967133) false).map Grid.toRows)
private def box14472_5_gram1_left : Option (Grid 12) := box14472_5_gram1_leftRows.map Grid.ofRows
private theorem box14472_5_gram1_left_eq : splitChild? row14472Orientation.signs box14472_5_gram1_run64 0 0 7 9 (48130245967133) false = box14472_5_gram1_left := by decide +kernel

private def box14472_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram1_run64 0 0 7 9 (48130245967133) true).map Grid.toRows)
private def box14472_5_gram1_right : Option (Grid 12) := box14472_5_gram1_rightRows.map Grid.ofRows
private theorem box14472_5_gram1_right_eq : splitChild? row14472Orientation.signs box14472_5_gram1_run64 0 0 7 9 (48130245967133) true = box14472_5_gram1_right := by decide +kernel

private def box14472_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram1_left.bind (run row14472Orientation.signs 18 0x94a0a0766084a78386716480a840614064a9a07696a46084a79387937093867164806140))).map Grid.toRows)
private def box14472_5_gram2_run0 : Option (Grid 12) := box14472_5_gram2_run0Rows.map Grid.ofRows
private theorem box14472_5_gram2_run0_eq : (box14472_5_gram1_left.bind (run row14472Orientation.signs 18 0x94a0a0766084a78386716480a840614064a9a07696a46084a79387937093867164806140)) = box14472_5_gram2_run0 := by decide +kernel

private theorem box14472_5_gram2_run : box14472_5_gram1_left.bind (run row14472Orientation.signs 18 0x94a0a0766084a78386716480a840614064a9a07696a46084a79387937093867164806140) = box14472_5_gram2_run0 :=
  box14472_5_gram2_run0_eq

def box14472_5_gram2 : Tree 12 := .close 18 0x94a0a0766084a78386716480a840614064a9a07696a46084a79387937093867164806140
private theorem box14472_5_gram2_checked : box14472_5_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_5_gram2_run (by decide +kernel)

private def box14472_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram1_right.bind (run row14472Orientation.signs 11 0x864064a9609796a486a46480a84086b7b69787937093))).map Grid.toRows)
private def box14472_5_gram3_run0 : Option (Grid 12) := box14472_5_gram3_run0Rows.map Grid.ofRows
private theorem box14472_5_gram3_run0_eq : (box14472_5_gram1_right.bind (run row14472Orientation.signs 11 0x864064a9609796a486a46480a84086b7b69787937093)) = box14472_5_gram3_run0 := by decide +kernel

private theorem box14472_5_gram3_run : box14472_5_gram1_right.bind (run row14472Orientation.signs 11 0x864064a9609796a486a46480a84086b7b69787937093) = box14472_5_gram3_run0 :=
  box14472_5_gram3_run0_eq

def box14472_5_gram3 : Tree 12 := .close 11 0x864064a9609796a486a46480a84086b7b69787937093
private theorem box14472_5_gram3_checked : box14472_5_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_5_gram3_run (by decide +kernel)

def box14472_5_gram1 : Tree 12 := .split 84 0x64a996a4608486716480614064a996a4608486716480614064a996a4608486716480614064a996a46084867164806140608486716480614060848671849064806140612086a9a094608490438043438140818671a73164806140a19460848193a8439143867164806140612086a96084804343814081867184906480614060848193a8439143904380434381408186718490612086a98193a8439143904380434381408161a3a341 7 9 (48130245967133) box14472_5_gram2 box14472_5_gram3
private theorem box14472_5_gram1_checked : box14472_5_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_5_gram1_run box14472_5_gram1_left_eq box14472_5_gram1_right_eq box14472_5_gram2_checked box14472_5_gram3_checked

private def box14472_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a394a194819391434081431061a3819391438043408143108193914380434081431081939143804340818490431040818193a843914380434310408184908193914380434310408184904081))).map Grid.toRows)
private def box14472_5_gram4_run0 : Option (Grid 12) := box14472_5_gram4_run0Rows.map Grid.ofRows
private theorem box14472_5_gram4_run0_eq : (box14472_5_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a394a194819391434081431061a3819391438043408143108193914380434081431081939143804340818490431040818193a843914380434310408184908193914380434310408184904081)) = box14472_5_gram4_run0 := by decide +kernel

private def box14472_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram4_run0.bind (run row14472Orientation.signs 7 0x86a9a394a1948193914340814310))).map Grid.toRows)
private def box14472_5_gram4_run32 : Option (Grid 12) := box14472_5_gram4_run32Rows.map Grid.ofRows
private theorem box14472_5_gram4_run32_eq : (box14472_5_gram4_run0.bind (run row14472Orientation.signs 7 0x86a9a394a1948193914340814310)) = box14472_5_gram4_run32 := by decide +kernel

private theorem box14472_5_gram4_run : box14472_5_gram0_right.bind (run row14472Orientation.signs 39 0x86a9a394a194819391434081431061a3819391438043408143108193914380434081431081939143804340818490431040818193a843914380434310408184908193914380434310408184904081) = box14472_5_gram4_run32 :=
  run_from_eq row14472Orientation.signs 32 7 0x86a9a394a194819391434081431061a3819391438043408143108193914380434081431081939143804340818490431040818193a843914380434310408184908193914380434310408184904081 box14472_5_gram4_run0_eq (box14472_5_gram4_run32_eq)

private def box14472_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram4_run32 0 0 7 9 (48130245967133) false).map Grid.toRows)
private def box14472_5_gram4_left : Option (Grid 12) := box14472_5_gram4_leftRows.map Grid.ofRows
private theorem box14472_5_gram4_left_eq : splitChild? row14472Orientation.signs box14472_5_gram4_run32 0 0 7 9 (48130245967133) false = box14472_5_gram4_left := by decide +kernel

private def box14472_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_5_gram4_run32 0 0 7 9 (48130245967133) true).map Grid.toRows)
private def box14472_5_gram4_right : Option (Grid 12) := box14472_5_gram4_rightRows.map Grid.ofRows
private theorem box14472_5_gram4_right_eq : splitChild? row14472Orientation.signs box14472_5_gram4_run32 0 0 7 9 (48130245967133) true = box14472_5_gram4_right := by decide +kernel

private def box14472_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram4_left.bind (run row14472Orientation.signs 31 0xa094a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a38793819370939173914380434081867161204310))).map Grid.toRows)
private def box14472_5_gram5_run0 : Option (Grid 12) := box14472_5_gram5_run0Rows.map Grid.ofRows
private theorem box14472_5_gram5_run0_eq : (box14472_5_gram4_left.bind (run row14472Orientation.signs 31 0xa094a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a38793819370939173914380434081867161204310)) = box14472_5_gram5_run0 := by decide +kernel

private theorem box14472_5_gram5_run : box14472_5_gram4_left.bind (run row14472Orientation.signs 31 0xa094a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a38793819370939173914380434081867161204310) = box14472_5_gram5_run0 :=
  box14472_5_gram5_run0_eq

def box14472_5_gram5 : Tree 12 := .close 31 0xa094a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a38793819370939173914380434081867161204310
private theorem box14472_5_gram5_checked : box14472_5_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_5_gram5_run (by decide +kernel)

private def box14472_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_5_gram4_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793))).map Grid.toRows)
private def box14472_5_gram6_run0 : Option (Grid 12) := box14472_5_gram6_run0Rows.map Grid.ofRows
private theorem box14472_5_gram6_run0_eq : (box14472_5_gram4_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793)) = box14472_5_gram6_run0 := by decide +kernel

private theorem box14472_5_gram6_run : box14472_5_gram4_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793) = box14472_5_gram6_run0 :=
  box14472_5_gram6_run0_eq

def box14472_5_gram6 : Tree 12 := .close 12 0xa062a2313240421042a6a0946084a231648086b7b6978793
private theorem box14472_5_gram6_checked : box14472_5_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_5_gram6_run (by decide +kernel)

def box14472_5_gram4 : Tree 12 := .split 39 0x86a9a394a194819391434081431061a3819391438043408143108193914380434081431081939143804340818490431040818193a843914380434310408184908193914380434310408184904081 7 9 (48130245967133) box14472_5_gram5 box14472_5_gram6
private theorem box14472_5_gram4_checked : box14472_5_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_5_gram4_run box14472_5_gram4_left_eq box14472_5_gram4_right_eq box14472_5_gram5_checked box14472_5_gram6_checked

def box14472_5_gram0 : Tree 12 := .split 8 0x21303210b04121303210a09321303210 3 4 (81574015623329) box14472_5_gram1 box14472_5_gram4
private theorem box14472_5_gram0_checked : box14472_5_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_5_start = true :=
  Tree.checkToFrom_split_eq box14472_5_gram0_run box14472_5_gram0_left_eq box14472_5_gram0_right_eq box14472_5_gram1_checked box14472_5_gram4_checked

def box14472_5 : CoherenceTree 12 := .box box14472_5_gram0

theorem box14472_5_checked : box14472_5.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box14472_5_gram0)
    box14472_5_start_eq box14472_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

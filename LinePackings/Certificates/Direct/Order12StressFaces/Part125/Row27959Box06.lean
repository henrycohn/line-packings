module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27959_6_start : Option (Grid 12) := box27959_6_startRows.map Grid.ofRows
private theorem box27959_6_start_eq : (some (angleStart row27959Pattern row27959Cuts (207851678114774, 208221114021707))) = box27959_6_start := by decide +kernel

private def box27959_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_start.bind (run row27959Orientation.signs 5 0x32107398a18443712150))).map Grid.toRows)
private def box27959_6_gram0_run0 : Option (Grid 12) := box27959_6_gram0_run0Rows.map Grid.ofRows
private theorem box27959_6_gram0_run0_eq : (box27959_6_start.bind (run row27959Orientation.signs 5 0x32107398a18443712150)) = box27959_6_gram0_run0 := by decide +kernel

private theorem box27959_6_gram0_run : box27959_6_start.bind (run row27959Orientation.signs 5 0x32107398a18443712150) = box27959_6_gram0_run0 :=
  box27959_6_gram0_run0_eq

private def box27959_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram0_run0 0 0 3 7 (95491676209200) false).map Grid.toRows)
private def box27959_6_gram0_left : Option (Grid 12) := box27959_6_gram0_leftRows.map Grid.ofRows
private theorem box27959_6_gram0_left_eq : splitChild? row27959Orientation.signs box27959_6_gram0_run0 0 0 3 7 (95491676209200) false = box27959_6_gram0_left := by decide +kernel

private def box27959_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram0_run0 0 0 3 7 (95491676209200) true).map Grid.toRows)
private def box27959_6_gram0_right : Option (Grid 12) := box27959_6_gram0_rightRows.map Grid.ofRows
private theorem box27959_6_gram0_right_eq : splitChild? row27959Orientation.signs box27959_6_gram0_run0 0 0 3 7 (95491676209200) true = box27959_6_gram0_right := by decide +kernel

private def box27959_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram0_left.bind (run row27959Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27959_6_gram1_run0 : Option (Grid 12) := box27959_6_gram1_run0Rows.map Grid.ofRows
private theorem box27959_6_gram1_run0_eq : (box27959_6_gram0_left.bind (run row27959Orientation.signs 1 0x4375)) = box27959_6_gram1_run0 := by decide +kernel

private theorem box27959_6_gram1_run : box27959_6_gram0_left.bind (run row27959Orientation.signs 1 0x4375) = box27959_6_gram1_run0 :=
  box27959_6_gram1_run0_eq

private def box27959_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram1_run0 0 0 3 7 (60493823307149) false).map Grid.toRows)
private def box27959_6_gram1_left : Option (Grid 12) := box27959_6_gram1_leftRows.map Grid.ofRows
private theorem box27959_6_gram1_left_eq : splitChild? row27959Orientation.signs box27959_6_gram1_run0 0 0 3 7 (60493823307149) false = box27959_6_gram1_left := by decide +kernel

private def box27959_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram1_run0 0 0 3 7 (60493823307149) true).map Grid.toRows)
private def box27959_6_gram1_right : Option (Grid 12) := box27959_6_gram1_rightRows.map Grid.ofRows
private theorem box27959_6_gram1_right_eq : splitChild? row27959Orientation.signs box27959_6_gram1_run0 0 0 3 7 (60493823307149) true = box27959_6_gram1_right := by decide +kernel

private def box27959_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram1_left.bind (run row27959Orientation.signs 32 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a05297813250a2b6b27352739173ba53b753a053a35297815341504140319230a2b6b27352739173ba53b753a2539143a35243715341a041327043759783537150717031))).map Grid.toRows)
private def box27959_6_gram2_run0 : Option (Grid 12) := box27959_6_gram2_run0Rows.map Grid.ofRows
private theorem box27959_6_gram2_run0_eq : (box27959_6_gram1_left.bind (run row27959Orientation.signs 32 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a05297813250a2b6b27352739173ba53b753a053a35297815341504140319230a2b6b27352739173ba53b753a2539143a35243715341a041327043759783537150717031)) = box27959_6_gram2_run0 := by decide +kernel

private def box27959_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram2_run0.bind (run row27959Orientation.signs 32 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a0529781))).map Grid.toRows)
private def box27959_6_gram2_run32 : Option (Grid 12) := box27959_6_gram2_run32Rows.map Grid.ofRows
private theorem box27959_6_gram2_run32_eq : (box27959_6_gram2_run0.bind (run row27959Orientation.signs 32 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a0529781)) = box27959_6_gram2_run32 := by decide +kernel

private def box27959_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram2_run32.bind (run row27959Orientation.signs 18 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b732))).map Grid.toRows)
private def box27959_6_gram2_run64 : Option (Grid 12) := box27959_6_gram2_run64Rows.map Grid.ofRows
private theorem box27959_6_gram2_run64_eq : (box27959_6_gram2_run32.bind (run row27959Orientation.signs 18 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b732)) = box27959_6_gram2_run64 := by decide +kernel

private theorem box27959_6_gram2_run : box27959_6_gram1_left.bind (run row27959Orientation.signs 82 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a05297813250a2b6b27352739173ba53b753a053a35297815341504140319230a2b6b27352739173ba53b753a2539143a35243715341a041327043759783537150717031) = box27959_6_gram2_run64 :=
  run_from_eq row27959Orientation.signs 32 50 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a05297813250a2b6b27352739173ba53b753a053a35297815341504140319230a2b6b27352739173ba53b753a2539143a35243715341a041327043759783537150717031 box27959_6_gram2_run0_eq (run_from_eq row27959Orientation.signs 32 18 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a0529781 box27959_6_gram2_run32_eq (box27959_6_gram2_run64_eq))

def box27959_6_gram2 : Tree 12 := .close 82 0xb42042a942a842b74297a2b692b6b2a696a5b475b09495749273ba53b253a352b052b73297818271974194a02190a2503250a540a2b692b6b2a696a5a0945273ba53b253a253a352a0529471954194a03250a2b6b27352739173ba53a253a352a05297813250a2b6b27352739173ba53b753a053a35297815341504140319230a2b6b27352739173ba53b753a2539143a35243715341a041327043759783537150717031
private theorem box27959_6_gram2_checked : box27959_6_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_6_gram2_run (by decide +kernel)

private def box27959_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram1_right.bind (run row27959Orientation.signs 8 0x9283827384713270b897978381737031))).map Grid.toRows)
private def box27959_6_gram3_run0 : Option (Grid 12) := box27959_6_gram3_run0Rows.map Grid.ofRows
private theorem box27959_6_gram3_run0_eq : (box27959_6_gram1_right.bind (run row27959Orientation.signs 8 0x9283827384713270b897978381737031)) = box27959_6_gram3_run0 := by decide +kernel

private theorem box27959_6_gram3_run : box27959_6_gram1_right.bind (run row27959Orientation.signs 8 0x9283827384713270b897978381737031) = box27959_6_gram3_run0 :=
  box27959_6_gram3_run0_eq

private def box27959_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram3_run0 0 0 3 7 (77992749758174) false).map Grid.toRows)
private def box27959_6_gram3_left : Option (Grid 12) := box27959_6_gram3_leftRows.map Grid.ofRows
private theorem box27959_6_gram3_left_eq : splitChild? row27959Orientation.signs box27959_6_gram3_run0 0 0 3 7 (77992749758174) false = box27959_6_gram3_left := by decide +kernel

private def box27959_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_6_gram3_run0 0 0 3 7 (77992749758174) true).map Grid.toRows)
private def box27959_6_gram3_right : Option (Grid 12) := box27959_6_gram3_rightRows.map Grid.ofRows
private theorem box27959_6_gram3_right_eq : splitChild? row27959Orientation.signs box27959_6_gram3_run0 0 0 3 7 (77992749758174) true = box27959_6_gram3_right := by decide +kernel

private def box27959_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram3_left.bind (run row27959Orientation.signs 32 0x92b6b2a696b4ba74a274a793b2739273b753a753b4534253a352a2819471a34153413270a2b6ba84a1849783b873b273527391738173b753b4535371437170313270))).map Grid.toRows)
private def box27959_6_gram4_run0 : Option (Grid 12) := box27959_6_gram4_run0Rows.map Grid.ofRows
private theorem box27959_6_gram4_run0_eq : (box27959_6_gram3_left.bind (run row27959Orientation.signs 32 0x92b6b2a696b4ba74a274a793b2739273b753a753b4534253a352a2819471a34153413270a2b6ba84a1849783b873b273527391738173b753b4535371437170313270)) = box27959_6_gram4_run0 := by decide +kernel

private def box27959_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram4_run0.bind (run row27959Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box27959_6_gram4_run32 : Option (Grid 12) := box27959_6_gram4_run32Rows.map Grid.ofRows
private theorem box27959_6_gram4_run32_eq : (box27959_6_gram4_run0.bind (run row27959Orientation.signs 1 0x92b6)) = box27959_6_gram4_run32 := by decide +kernel

private theorem box27959_6_gram4_run : box27959_6_gram3_left.bind (run row27959Orientation.signs 33 0x92b6b2a696b4ba74a274a793b2739273b753a753b4534253a352a2819471a34153413270a2b6ba84a1849783b873b273527391738173b753b4535371437170313270) = box27959_6_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 1 0x92b6b2a696b4ba74a274a793b2739273b753a753b4534253a352a2819471a34153413270a2b6ba84a1849783b873b273527391738173b753b4535371437170313270 box27959_6_gram4_run0_eq (box27959_6_gram4_run32_eq)

def box27959_6_gram4 : Tree 12 := .close 33 0x92b6b2a696b4ba74a274a793b2739273b753a753b4534253a352a2819471a34153413270a2b6ba84a1849783b873b273527391738173b753b4535371437170313270
private theorem box27959_6_gram4_checked : box27959_6_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27959_6_gram4_run (by decide +kernel)

private def box27959_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram3_right.bind (run row27959Orientation.signs 26 0x21a9a2b692b6b2a696b4a184927391732173ba53b253a352a28194718471a34153413270a1849783827391738173217343717031))).map Grid.toRows)
private def box27959_6_gram5_run0 : Option (Grid 12) := box27959_6_gram5_run0Rows.map Grid.ofRows
private theorem box27959_6_gram5_run0_eq : (box27959_6_gram3_right.bind (run row27959Orientation.signs 26 0x21a9a2b692b6b2a696b4a184927391732173ba53b253a352a28194718471a34153413270a1849783827391738173217343717031)) = box27959_6_gram5_run0 := by decide +kernel

private theorem box27959_6_gram5_run : box27959_6_gram3_right.bind (run row27959Orientation.signs 26 0x21a9a2b692b6b2a696b4a184927391732173ba53b253a352a28194718471a34153413270a1849783827391738173217343717031) = box27959_6_gram5_run0 :=
  box27959_6_gram5_run0_eq

def box27959_6_gram5 : Tree 12 := .close 26 0x21a9a2b692b6b2a696b4a184927391732173ba53b253a352a28194718471a34153413270a1849783827391738173217343717031
private theorem box27959_6_gram5_checked : box27959_6_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27959_6_gram5_run (by decide +kernel)

def box27959_6_gram3 : Tree 12 := .split 8 0x9283827384713270b897978381737031 3 7 (77992749758174) box27959_6_gram4 box27959_6_gram5
private theorem box27959_6_gram3_checked : box27959_6_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_6_gram3_run box27959_6_gram3_left_eq box27959_6_gram3_right_eq box27959_6_gram4_checked box27959_6_gram5_checked

def box27959_6_gram1 : Tree 12 := .split 1 0x4375 3 7 (60493823307149) box27959_6_gram2 box27959_6_gram3
private theorem box27959_6_gram1_checked : box27959_6_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_6_gram1_run box27959_6_gram1_left_eq box27959_6_gram1_right_eq box27959_6_gram2_checked box27959_6_gram3_checked

private def box27959_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_6_gram0_right.bind (run row27959Orientation.signs 27 0x21a8a2b6ba84a184b87382738173b753b453b25384715371437182715271435021303210739897835021213032107398978321733271))).map Grid.toRows)
private def box27959_6_gram6_run0 : Option (Grid 12) := box27959_6_gram6_run0Rows.map Grid.ofRows
private theorem box27959_6_gram6_run0_eq : (box27959_6_gram0_right.bind (run row27959Orientation.signs 27 0x21a8a2b6ba84a184b87382738173b753b453b25384715371437182715271435021303210739897835021213032107398978321733271)) = box27959_6_gram6_run0 := by decide +kernel

private theorem box27959_6_gram6_run : box27959_6_gram0_right.bind (run row27959Orientation.signs 27 0x21a8a2b6ba84a184b87382738173b753b453b25384715371437182715271435021303210739897835021213032107398978321733271) = box27959_6_gram6_run0 :=
  box27959_6_gram6_run0_eq

def box27959_6_gram6 : Tree 12 := .close 27 0x21a8a2b6ba84a184b87382738173b753b453b25384715371437182715271435021303210739897835021213032107398978321733271
private theorem box27959_6_gram6_checked : box27959_6_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_6_gram6_run (by decide +kernel)

def box27959_6_gram0 : Tree 12 := .split 5 0x32107398a18443712150 3 7 (95491676209200) box27959_6_gram1 box27959_6_gram6
private theorem box27959_6_gram0_checked : box27959_6_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_6_start = true :=
  Tree.checkToFrom_split_eq box27959_6_gram0_run box27959_6_gram0_left_eq box27959_6_gram0_right_eq box27959_6_gram1_checked box27959_6_gram6_checked

def box27959_6 : CoherenceTree 12 := .box box27959_6_gram0

theorem box27959_6_checked : box27959_6.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27959_6_gram0)
    box27959_6_start_eq box27959_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

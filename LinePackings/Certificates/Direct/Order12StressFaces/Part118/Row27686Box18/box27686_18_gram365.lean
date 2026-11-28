module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram365_run : box27686_18_gram351_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram351_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram351_right

private def box27686_18_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_right 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram365_left : Option (Grid 12) := box27686_18_gram365_leftRows.map Grid.ofRows
private theorem box27686_18_gram365_left_eq : splitChild? row27686Orientation.signs box27686_18_gram351_right 0 0 3 7 (-18970789882913) false = box27686_18_gram365_left := by decide +kernel

private def box27686_18_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_right 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram365_right : Option (Grid 12) := box27686_18_gram365_rightRows.map Grid.ofRows
private theorem box27686_18_gram365_right_eq : splitChild? row27686Orientation.signs box27686_18_gram351_right 0 0 3 7 (-18970789882913) true = box27686_18_gram365_right := by decide +kernel

private def box27686_18_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram365_left.bind (run row27686Orientation.signs 14 0x8471849380919871974097414031327087a375a39143a37143717031))).map Grid.toRows)
private def box27686_18_gram366_run0 : Option (Grid 12) := box27686_18_gram366_run0Rows.map Grid.ofRows
private theorem box27686_18_gram366_run0_eq : (box27686_18_gram365_left.bind (run row27686Orientation.signs 14 0x8471849380919871974097414031327087a375a39143a37143717031)) = box27686_18_gram366_run0 := by decide +kernel

private theorem box27686_18_gram366_run : box27686_18_gram365_left.bind (run row27686Orientation.signs 14 0x8471849380919871974097414031327087a375a39143a37143717031) = box27686_18_gram366_run0 :=
  box27686_18_gram366_run0_eq

private def box27686_18_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram366_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram366_left : Option (Grid 12) := box27686_18_gram366_leftRows.map Grid.ofRows
private theorem box27686_18_gram366_left_eq : splitChild? row27686Orientation.signs box27686_18_gram366_run0 0 0 1 10 (149803737569230) false = box27686_18_gram366_left := by decide +kernel

private def box27686_18_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram366_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram366_right : Option (Grid 12) := box27686_18_gram366_rightRows.map Grid.ofRows
private theorem box27686_18_gram366_right_eq : splitChild? row27686Orientation.signs box27686_18_gram366_run0 0 0 1 10 (149803737569230) true = box27686_18_gram366_right := by decide +kernel

private def box27686_18_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram366_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471))).map Grid.toRows)
private def box27686_18_gram367_run0 : Option (Grid 12) := box27686_18_gram367_run0Rows.map Grid.ofRows
private theorem box27686_18_gram367_run0_eq : (box27686_18_gram366_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471)) = box27686_18_gram367_run0 := by decide +kernel

private theorem box27686_18_gram367_run : box27686_18_gram366_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471) = box27686_18_gram367_run0 :=
  box27686_18_gram367_run0_eq

private def box27686_18_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram367_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram367_left : Option (Grid 12) := box27686_18_gram367_leftRows.map Grid.ofRows
private theorem box27686_18_gram367_left_eq : splitChild? row27686Orientation.signs box27686_18_gram367_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram367_left := by decide +kernel

private def box27686_18_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram367_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram367_right : Option (Grid 12) := box27686_18_gram367_rightRows.map Grid.ofRows
private theorem box27686_18_gram367_right_eq : splitChild? row27686Orientation.signs box27686_18_gram367_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram367_right := by decide +kernel

private def box27686_18_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram367_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173a0519740b39887a398735273a341a0415041973150314031327097409140b79475a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram368_run0 : Option (Grid 12) := box27686_18_gram368_run0Rows.map Grid.ofRows
private theorem box27686_18_gram368_run0_eq : (box27686_18_gram367_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173a0519740b39887a398735273a341a0415041973150314031327097409140b79475a154a1a471a371537143717031)) = box27686_18_gram368_run0 := by decide +kernel

private def box27686_18_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram368_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b3a9a9b8b7a8b573))).map Grid.toRows)
private def box27686_18_gram368_run32 : Option (Grid 12) := box27686_18_gram368_run32Rows.map Grid.ofRows
private theorem box27686_18_gram368_run32_eq : (box27686_18_gram368_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b3a9a9b8b7a8b573)) = box27686_18_gram368_run32 := by decide +kernel

private theorem box27686_18_gram368_run : box27686_18_gram367_left.bind (run row27686Orientation.signs 40 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173a0519740b39887a398735273a341a0415041973150314031327097409140b79475a154a1a471a371537143717031) = box27686_18_gram368_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173a0519740b39887a398735273a341a0415041973150314031327097409140b79475a154a1a471a371537143717031 box27686_18_gram368_run0_eq (box27686_18_gram368_run32_eq)

def box27686_18_gram368 : Tree 12 := .close 40 0xb265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173a0519740b39887a398735273a341a0415041973150314031327097409140b79475a154a1a471a371537143717031
private theorem box27686_18_gram368_checked : box27686_18_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram368_run (by decide +kernel)

private def box27686_18_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram367_right.bind (run row27686Orientation.signs 32 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a65363526052a0519731974091406320b39880a387939873a273527390436052a04180415041503140313270974087a38493527375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram369_run0 : Option (Grid 12) := box27686_18_gram369_run0Rows.map Grid.ofRows
private theorem box27686_18_gram369_run0_eq : (box27686_18_gram367_right.bind (run row27686Orientation.signs 32 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a65363526052a0519731974091406320b39880a387939873a273527390436052a04180415041503140313270974087a38493527375a154a1a471a371537143717031)) = box27686_18_gram369_run0 := by decide +kernel

private def box27686_18_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram369_run0.bind (run row27686Orientation.signs 32 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a653))).map Grid.toRows)
private def box27686_18_gram369_run32 : Option (Grid 12) := box27686_18_gram369_run32Rows.map Grid.ofRows
private theorem box27686_18_gram369_run32_eq : (box27686_18_gram369_run0.bind (run row27686Orientation.signs 32 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a653)) = box27686_18_gram369_run32 := by decide +kernel

private def box27686_18_gram369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram369_run32.bind (run row27686Orientation.signs 6 0x90515031539795b697a396a3))).map Grid.toRows)
private def box27686_18_gram369_run64 : Option (Grid 12) := box27686_18_gram369_run64Rows.map Grid.ofRows
private theorem box27686_18_gram369_run64_eq : (box27686_18_gram369_run32.bind (run row27686Orientation.signs 6 0x90515031539795b697a396a3)) = box27686_18_gram369_run64 := by decide +kernel

private theorem box27686_18_gram369_run : box27686_18_gram367_right.bind (run row27686Orientation.signs 70 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a65363526052a0519731974091406320b39880a387939873a273527390436052a04180415041503140313270974087a38493527375a154a1a471a371537143717031) = box27686_18_gram369_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a65363526052a0519731974091406320b39880a387939873a273527390436052a04180415041503140313270974087a38493527375a154a1a471a371537143717031 box27686_18_gram369_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a653 box27686_18_gram369_run32_eq (box27686_18_gram369_run64_eq))

def box27686_18_gram369 : Tree 12 := .close 70 0x90515031539795b697a396a3a65363b9a9b8b375b79292a0ba90a9b8b7a8b265b065b083b573b792ba32b265b794b5739273973192a0a94091409610b39861a5b794b783908398739173a65363526052a0519731974091406320b39880a387939873a273527390436052a04180415041503140313270974087a38493527375a154a1a471a371537143717031
private theorem box27686_18_gram369_checked : box27686_18_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram369_run (by decide +kernel)

def box27686_18_gram367 : Tree 12 := .split 4 0x984080a3a041a471 1 7 (-103808708221116) box27686_18_gram368 box27686_18_gram369
private theorem box27686_18_gram367_checked : box27686_18_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram367_run box27686_18_gram367_left_eq box27686_18_gram367_right_eq box27686_18_gram368_checked box27686_18_gram369_checked

private def box27686_18_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram366_right.bind (run row27686Orientation.signs 5 0xa041984080a3a471a041))).map Grid.toRows)
private def box27686_18_gram370_run0 : Option (Grid 12) := box27686_18_gram370_run0Rows.map Grid.ofRows
private theorem box27686_18_gram370_run0_eq : (box27686_18_gram366_right.bind (run row27686Orientation.signs 5 0xa041984080a3a471a041)) = box27686_18_gram370_run0 := by decide +kernel

private theorem box27686_18_gram370_run : box27686_18_gram366_right.bind (run row27686Orientation.signs 5 0xa041984080a3a471a041) = box27686_18_gram370_run0 :=
  box27686_18_gram370_run0_eq

private def box27686_18_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram370_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram370_left : Option (Grid 12) := box27686_18_gram370_leftRows.map Grid.ofRows
private theorem box27686_18_gram370_left_eq : splitChild? row27686Orientation.signs box27686_18_gram370_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram370_left := by decide +kernel

private def box27686_18_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram370_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram370_right : Option (Grid 12) := box27686_18_gram370_rightRows.map Grid.ofRows
private theorem box27686_18_gram370_right_eq : splitChild? row27686Orientation.signs box27686_18_gram370_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram370_right := by decide +kernel

private def box27686_18_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram370_left.bind (run row27686Orientation.signs 32 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b57380915371973197409140b398b79475a380a38793b7839783908398735273917353718741a041804140313270974087a380a38493a983a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram371_run0 : Option (Grid 12) := box27686_18_gram371_run0Rows.map Grid.ofRows
private theorem box27686_18_gram371_run0_eq : (box27686_18_gram370_left.bind (run row27686Orientation.signs 32 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b57380915371973197409140b398b79475a380a38793b7839783908398735273917353718741a041804140313270974087a380a38493a983a07375a1a471a37143717031)) = box27686_18_gram371_run0 := by decide +kernel

private def box27686_18_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram371_run0.bind (run row27686Orientation.signs 23 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b5738091))).map Grid.toRows)
private def box27686_18_gram371_run32 : Option (Grid 12) := box27686_18_gram371_run32Rows.map Grid.ofRows
private theorem box27686_18_gram371_run32_eq : (box27686_18_gram371_run0.bind (run row27686Orientation.signs 23 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b5738091)) = box27686_18_gram371_run32 := by decide +kernel

private theorem box27686_18_gram371_run : box27686_18_gram370_left.bind (run row27686Orientation.signs 55 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b57380915371973197409140b398b79475a380a38793b7839783908398735273917353718741a041804140313270974087a380a38493a983a07375a1a471a37143717031) = box27686_18_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b57380915371973197409140b398b79475a380a38793b7839783908398735273917353718741a041804140313270974087a380a38493a983a07375a1a471a37143717031 box27686_18_gram371_run0_eq (box27686_18_gram371_run32_eq)

def box27686_18_gram371 : Tree 12 := .close 55 0xa731a3b9b375b7a3ba93b793b573b732ba81a940b7a8b398b198b375b265b794b193ba83b78390839873b57380915371973197409140b398b79475a380a38793b7839783908398735273917353718741a041804140313270974087a380a38493a983a07375a1a471a37143717031
private theorem box27686_18_gram371_checked : box27686_18_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram370_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram371_run (by decide +kernel)

private def box27686_18_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram370_right.bind (run row27686Orientation.signs 32 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a65363526052857132a0a94097406320b398a67590a387939873a27352736052a031503140313270a940974087a3a9835273a073507375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_18_gram372_run0 : Option (Grid 12) := box27686_18_gram372_run0Rows.map Grid.ofRows
private theorem box27686_18_gram372_run0_eq : (box27686_18_gram370_right.bind (run row27686Orientation.signs 32 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a65363526052857132a0a94097406320b398a67590a387939873a27352736052a031503140313270a940974087a3a9835273a073507375a1a471a3716371537143717031)) = box27686_18_gram372_run0 := by decide +kernel

private def box27686_18_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram372_run0.bind (run row27686Orientation.signs 28 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a6536352))).map Grid.toRows)
private def box27686_18_gram372_run32 : Option (Grid 12) := box27686_18_gram372_run32Rows.map Grid.ofRows
private theorem box27686_18_gram372_run32_eq : (box27686_18_gram372_run0.bind (run row27686Orientation.signs 28 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a6536352)) = box27686_18_gram372_run32 := by decide +kernel

private theorem box27686_18_gram372_run : box27686_18_gram370_right.bind (run row27686Orientation.signs 60 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a65363526052857132a0a94097406320b398a67590a387939873a27352736052a031503140313270a940974087a3a9835273a073507375a1a471a3716371537143717031) = box27686_18_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a65363526052857132a0a94097406320b398a67590a387939873a27352736052a031503140313270a940974087a3a9835273a073507375a1a471a3716371537143717031 box27686_18_gram372_run0_eq (box27686_18_gram372_run32_eq)

def box27686_18_gram372 : Tree 12 := .close 60 0x85b995b69673b57385737692635276329731962132a091409610b7a861a592a390a38793ba83b78398739573a273527391732173a65363526052857132a0a94097406320b398a67590a387939873a27352736052a031503140313270a940974087a3a9835273a073507375a1a471a3716371537143717031
private theorem box27686_18_gram372_checked : box27686_18_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram370_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram372_run (by decide +kernel)

def box27686_18_gram370 : Tree 12 := .split 5 0xa041984080a3a471a041 1 7 (-103808708221116) box27686_18_gram371 box27686_18_gram372
private theorem box27686_18_gram370_checked : box27686_18_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram366_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram370_run box27686_18_gram370_left_eq box27686_18_gram370_right_eq box27686_18_gram371_checked box27686_18_gram372_checked

def box27686_18_gram366 : Tree 12 := .split 14 0x8471849380919871974097414031327087a375a39143a37143717031 1 10 (149803737569230) box27686_18_gram367 box27686_18_gram370
private theorem box27686_18_gram366_checked : box27686_18_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram365_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram366_run box27686_18_gram366_left_eq box27686_18_gram366_right_eq box27686_18_gram367_checked box27686_18_gram370_checked

private def box27686_18_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram365_right.bind (run row27686Orientation.signs 5 0x3270a940a073a3717031))).map Grid.toRows)
private def box27686_18_gram373_run0 : Option (Grid 12) := box27686_18_gram373_run0Rows.map Grid.ofRows
private theorem box27686_18_gram373_run0_eq : (box27686_18_gram365_right.bind (run row27686Orientation.signs 5 0x3270a940a073a3717031)) = box27686_18_gram373_run0 := by decide +kernel

private theorem box27686_18_gram373_run : box27686_18_gram365_right.bind (run row27686Orientation.signs 5 0x3270a940a073a3717031) = box27686_18_gram373_run0 :=
  box27686_18_gram373_run0_eq

private def box27686_18_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram373_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram373_left : Option (Grid 12) := box27686_18_gram373_leftRows.map Grid.ofRows
private theorem box27686_18_gram373_left_eq : splitChild? row27686Orientation.signs box27686_18_gram373_run0 0 0 1 10 (149803737569230) false = box27686_18_gram373_left := by decide +kernel

private def box27686_18_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram373_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram373_right : Option (Grid 12) := box27686_18_gram373_rightRows.map Grid.ofRows
private theorem box27686_18_gram373_right_eq : splitChild? row27686Orientation.signs box27686_18_gram373_run0 0 0 1 10 (149803737569230) true = box27686_18_gram373_right := by decide +kernel

private theorem box27686_18_gram374_run : box27686_18_gram373_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram373_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram373_left

private def box27686_18_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram373_left 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram374_left : Option (Grid 12) := box27686_18_gram374_leftRows.map Grid.ofRows
private theorem box27686_18_gram374_left_eq : splitChild? row27686Orientation.signs box27686_18_gram373_left 0 0 1 7 (-103808708221116) false = box27686_18_gram374_left := by decide +kernel

private def box27686_18_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram373_left 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram374_right : Option (Grid 12) := box27686_18_gram374_rightRows.map Grid.ofRows
private theorem box27686_18_gram374_right_eq : splitChild? row27686Orientation.signs box27686_18_gram373_left 0 0 1 7 (-103808708221116) true = box27686_18_gram374_right := by decide +kernel

private def box27686_18_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram374_left.bind (run row27686Orientation.signs 13 0x984084a780a3879384939871a041974087a375a1a47197417031))).map Grid.toRows)
private def box27686_18_gram375_run0 : Option (Grid 12) := box27686_18_gram375_run0Rows.map Grid.ofRows
private theorem box27686_18_gram375_run0_eq : (box27686_18_gram374_left.bind (run row27686Orientation.signs 13 0x984084a780a3879384939871a041974087a375a1a47197417031)) = box27686_18_gram375_run0 := by decide +kernel

private theorem box27686_18_gram375_run : box27686_18_gram374_left.bind (run row27686Orientation.signs 13 0x984084a780a3879384939871a041974087a375a1a47197417031) = box27686_18_gram375_run0 :=
  box27686_18_gram375_run0_eq

private def box27686_18_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram375_run0 0 0 3 7 (-13016360563511) false).map Grid.toRows)
private def box27686_18_gram375_left : Option (Grid 12) := box27686_18_gram375_leftRows.map Grid.ofRows
private theorem box27686_18_gram375_left_eq : splitChild? row27686Orientation.signs box27686_18_gram375_run0 0 0 3 7 (-13016360563511) false = box27686_18_gram375_left := by decide +kernel

private def box27686_18_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram375_run0 0 0 3 7 (-13016360563511) true).map Grid.toRows)
private def box27686_18_gram375_right : Option (Grid 12) := box27686_18_gram375_rightRows.map Grid.ofRows
private theorem box27686_18_gram375_right_eq : splitChild? row27686Orientation.signs box27686_18_gram375_run0 0 0 3 7 (-13016360563511) true = box27686_18_gram375_right := by decide +kernel

private def box27686_18_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram375_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b398b198b1939873a2735273917381733270a9409740b398b79497a387a3a9839873a0739073a37153717031))).map Grid.toRows)
private def box27686_18_gram376_run0 : Option (Grid 12) := box27686_18_gram376_run0Rows.map Grid.ofRows
private theorem box27686_18_gram376_run0_eq : (box27686_18_gram375_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b398b198b1939873a2735273917381733270a9409740b398b79497a387a3a9839873a0739073a37153717031)) = box27686_18_gram376_run0 := by decide +kernel

private theorem box27686_18_gram376_run : box27686_18_gram375_left.bind (run row27686Orientation.signs 28 0x52b6b2a3b573ba81b781b3a9b398b198b1939873a2735273917381733270a9409740b398b79497a387a3a9839873a0739073a37153717031) = box27686_18_gram376_run0 :=
  box27686_18_gram376_run0_eq

def box27686_18_gram376 : Tree 12 := .close 28 0x52b6b2a3b573ba81b781b3a9b398b198b1939873a2735273917381733270a9409740b398b79497a387a3a9839873a0739073a37153717031
private theorem box27686_18_gram376_checked : box27686_18_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram376_run (by decide +kernel)

private def box27686_18_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram375_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a27352733270a940b398b79497a387a3a983b7839873a0739073a37153717031))).map Grid.toRows)
private def box27686_18_gram377_run0 : Option (Grid 12) := box27686_18_gram377_run0Rows.map Grid.ofRows
private theorem box27686_18_gram377_run0_eq : (box27686_18_gram375_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a27352733270a940b398b79497a387a3a983b7839873a0739073a37153717031)) = box27686_18_gram377_run0 := by decide +kernel

private theorem box27686_18_gram377_run : box27686_18_gram375_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a27352733270a940b398b79497a387a3a983b7839873a0739073a37153717031) = box27686_18_gram377_run0 :=
  box27686_18_gram377_run0_eq

def box27686_18_gram377 : Tree 12 := .close 26 0x52b6b2a3b573ba32b3a9b398b265b7839873b573a27352733270a940b398b79497a387a3a983b7839873a0739073a37153717031
private theorem box27686_18_gram377_checked : box27686_18_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram377_run (by decide +kernel)

def box27686_18_gram375 : Tree 12 := .split 13 0x984084a780a3879384939871a041974087a375a1a47197417031 3 7 (-13016360563511) box27686_18_gram376 box27686_18_gram377
private theorem box27686_18_gram375_checked : box27686_18_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram375_run box27686_18_gram375_left_eq box27686_18_gram375_right_eq box27686_18_gram376_checked box27686_18_gram377_checked

private def box27686_18_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram374_right.bind (run row27686Orientation.signs 24 0x50316320605298409740849352738073987184715371503140313270974084a787a375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_18_gram378_run0 : Option (Grid 12) := box27686_18_gram378_run0Rows.map Grid.ofRows
private theorem box27686_18_gram378_run0_eq : (box27686_18_gram374_right.bind (run row27686Orientation.signs 24 0x50316320605298409740849352738073987184715371503140313270974084a787a375a1a471a3715371437197417031)) = box27686_18_gram378_run0 := by decide +kernel

private theorem box27686_18_gram378_run : box27686_18_gram374_right.bind (run row27686Orientation.signs 24 0x50316320605298409740849352738073987184715371503140313270974084a787a375a1a471a3715371437197417031) = box27686_18_gram378_run0 :=
  box27686_18_gram378_run0_eq

private def box27686_18_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram378_run0 0 0 3 7 (-13016360563511) false).map Grid.toRows)
private def box27686_18_gram378_left : Option (Grid 12) := box27686_18_gram378_leftRows.map Grid.ofRows
private theorem box27686_18_gram378_left_eq : splitChild? row27686Orientation.signs box27686_18_gram378_run0 0 0 3 7 (-13016360563511) false = box27686_18_gram378_left := by decide +kernel

private def box27686_18_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram378_run0 0 0 3 7 (-13016360563511) true).map Grid.toRows)
private def box27686_18_gram378_right : Option (Grid 12) := box27686_18_gram378_rightRows.map Grid.ofRows
private theorem box27686_18_gram378_right_eq : splitChild? row27686Orientation.signs box27686_18_gram378_run0 0 0 3 7 (-13016360563511) true = box27686_18_gram378_right := by decide +kernel

private def box27686_18_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram378_left.bind (run row27686Orientation.signs 32 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5879390839873a273827352739173817321738073a653635260525371a051a0418041503140313270974087a375a38793849352735073a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram379_run0 : Option (Grid 12) := box27686_18_gram379_run0Rows.map Grid.ofRows
private theorem box27686_18_gram379_run0_eq : (box27686_18_gram378_left.bind (run row27686Orientation.signs 32 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5879390839873a273827352739173817321738073a653635260525371a051a0418041503140313270974087a375a38793849352735073a3715371437170313270)) = box27686_18_gram379_run0 := by decide +kernel

private def box27686_18_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram379_run0.bind (run row27686Orientation.signs 32 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5))).map Grid.toRows)
private def box27686_18_gram379_run32 : Option (Grid 12) := box27686_18_gram379_run32Rows.map Grid.ofRows
private theorem box27686_18_gram379_run32_eq : (box27686_18_gram379_run0.bind (run row27686Orientation.signs 32 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5)) = box27686_18_gram379_run32 := by decide +kernel

private def box27686_18_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram379_run32.bind (run row27686Orientation.signs 10 0x9562965296819261962192a09140961086b960a9))).map Grid.toRows)
private def box27686_18_gram379_run64 : Option (Grid 12) := box27686_18_gram379_run64Rows.map Grid.ofRows
private theorem box27686_18_gram379_run64_eq : (box27686_18_gram379_run32.bind (run row27686Orientation.signs 10 0x9562965296819261962192a09140961086b960a9)) = box27686_18_gram379_run64 := by decide +kernel

private theorem box27686_18_gram379_run : box27686_18_gram378_left.bind (run row27686Orientation.signs 74 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5879390839873a273827352739173817321738073a653635260525371a051a0418041503140313270974087a375a38793849352735073a3715371437170313270) = box27686_18_gram379_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5879390839873a273827352739173817321738073a653635260525371a051a0418041503140313270974087a375a38793849352735073a3715371437170313270 box27686_18_gram379_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5 box27686_18_gram379_run32_eq (box27686_18_gram379_run64_eq))

def box27686_18_gram379 : Tree 12 := .close 74 0x9562965296819261962192a09140961086b960a9a9b896b895b661a5a6759083b5737632ba81a6218621a940961086b996b8b19861a5b794b193b783987395739173817380736052a621862197409610b39861a5879390839873a273827352739173817321738073a653635260525371a051a0418041503140313270974087a375a38793849352735073a3715371437170313270
private theorem box27686_18_gram379_checked : box27686_18_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram379_run (by decide +kernel)

private def box27686_18_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram378_right.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873a27382735273917381732173807360525371a0518041a62132709740b39861a587a375a387938493a9839873a273527321735073a6536352a371537170313270))).map Grid.toRows)
private def box27686_18_gram380_run0 : Option (Grid 12) := box27686_18_gram380_run0Rows.map Grid.ofRows
private theorem box27686_18_gram380_run0_eq : (box27686_18_gram378_right.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873a27382735273917381732173807360525371a0518041a62132709740b39861a587a375a387938493a9839873a273527321735073a6536352a371537170313270)) = box27686_18_gram380_run0 := by decide +kernel

private def box27686_18_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram380_run0.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873))).map Grid.toRows)
private def box27686_18_gram380_run32 : Option (Grid 12) := box27686_18_gram380_run32Rows.map Grid.ofRows
private theorem box27686_18_gram380_run32_eq : (box27686_18_gram380_run0.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873)) = box27686_18_gram380_run32 := by decide +kernel

private def box27686_18_gram380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram380_run32.bind (run row27686Orientation.signs 11 0x769396739753769263729762956276919681862186b9))).map Grid.toRows)
private def box27686_18_gram380_run64 : Option (Grid 12) := box27686_18_gram380_run64Rows.map Grid.ofRows
private theorem box27686_18_gram380_run64_eq : (box27686_18_gram380_run32.bind (run row27686Orientation.signs 11 0x769396739753769263729762956276919681862186b9)) = box27686_18_gram380_run64 := by decide +kernel

private theorem box27686_18_gram380_run : box27686_18_gram378_right.bind (run row27686Orientation.signs 75 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873a27382735273917381732173807360525371a0518041a62132709740b39861a587a375a387938493a9839873a273527321735073a6536352a371537170313270) = box27686_18_gram380_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873a27382735273917381732173807360525371a0518041a62132709740b39861a587a375a387938493a9839873a273527321735073a6536352a371537170313270 box27686_18_gram380_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873 box27686_18_gram380_run32_eq (box27686_18_gram380_run64_eq))

def box27686_18_gram380 : Tree 12 := .close 75 0x769396739753769263729762956276919681862186b963b996b861a5b375b792a621862192a0a9409140961086b996b861a5b2659083b573817380736052a62186219610b39861a5b79492a38793b783978390839873a27382735273917381732173807360525371a0518041a62132709740b39861a587a375a387938493a9839873a273527321735073a6536352a371537170313270
private theorem box27686_18_gram380_checked : box27686_18_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram380_run (by decide +kernel)

def box27686_18_gram378 : Tree 12 := .split 24 0x50316320605298409740849352738073987184715371503140313270974084a787a375a1a471a3715371437197417031 3 7 (-13016360563511) box27686_18_gram379 box27686_18_gram380
private theorem box27686_18_gram378_checked : box27686_18_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram378_run box27686_18_gram378_left_eq box27686_18_gram378_right_eq box27686_18_gram379_checked box27686_18_gram380_checked

def box27686_18_gram374 : Tree 12 := .split 0 0x0 1 7 (-103808708221116) box27686_18_gram375 box27686_18_gram378
private theorem box27686_18_gram374_checked : box27686_18_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram374_run box27686_18_gram374_left_eq box27686_18_gram374_right_eq box27686_18_gram375_checked box27686_18_gram378_checked

private def box27686_18_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram373_right.bind (run row27686Orientation.signs 10 0x87a3a341a04184a798a387a387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram381_run0 : Option (Grid 12) := box27686_18_gram381_run0Rows.map Grid.ofRows
private theorem box27686_18_gram381_run0_eq : (box27686_18_gram373_right.bind (run row27686Orientation.signs 10 0x87a3a341a04184a798a387a387a175a1a471a371)) = box27686_18_gram381_run0 := by decide +kernel

private theorem box27686_18_gram381_run : box27686_18_gram373_right.bind (run row27686Orientation.signs 10 0x87a3a341a04184a798a387a387a175a1a471a371) = box27686_18_gram381_run0 :=
  box27686_18_gram381_run0_eq

private def box27686_18_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram381_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram381_left : Option (Grid 12) := box27686_18_gram381_leftRows.map Grid.ofRows
private theorem box27686_18_gram381_left_eq : splitChild? row27686Orientation.signs box27686_18_gram381_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram381_left := by decide +kernel

private def box27686_18_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram381_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram381_right : Option (Grid 12) := box27686_18_gram381_rightRows.map Grid.ofRows
private theorem box27686_18_gram381_right_eq : splitChild? row27686Orientation.signs box27686_18_gram381_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram381_right := by decide +kernel

private def box27686_18_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram381_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173817353719740b39887a375a392a390a380a387939873a273a341a04140313270a9409840974087a38493a983a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_18_gram382_run0 : Option (Grid 12) := box27686_18_gram382_run0Rows.map Grid.ofRows
private theorem box27686_18_gram382_run0_eq : (box27686_18_gram381_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173817353719740b39887a375a392a390a380a387939873a273a341a04140313270a9409840974087a38493a983a073807375a1a4718471a3715371437197417031)) = box27686_18_gram382_run0 := by decide +kernel

private def box27686_18_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram382_run0.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173))).map Grid.toRows)
private def box27686_18_gram382_run32 : Option (Grid 12) := box27686_18_gram382_run32Rows.map Grid.ofRows
private theorem box27686_18_gram382_run32_eq : (box27686_18_gram382_run0.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173)) = box27686_18_gram382_run32 := by decide +kernel

private def box27686_18_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram382_run32.bind (run row27686Orientation.signs 2 0x52b6b573))).map Grid.toRows)
private def box27686_18_gram382_run64 : Option (Grid 12) := box27686_18_gram382_run64Rows.map Grid.ofRows
private theorem box27686_18_gram382_run64_eq : (box27686_18_gram382_run32.bind (run row27686Orientation.signs 2 0x52b6b573)) = box27686_18_gram382_run64 := by decide +kernel

private theorem box27686_18_gram382_run : box27686_18_gram381_left.bind (run row27686Orientation.signs 66 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173817353719740b39887a375a392a390a380a387939873a273a341a04140313270a9409840974087a38493a983a073807375a1a4718471a3715371437197417031) = box27686_18_gram382_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173817353719740b39887a375a392a390a380a387939873a273a341a04140313270a9409840974087a38493a983a073807375a1a4718471a3715371437197417031 box27686_18_gram382_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173 box27686_18_gram382_run32_eq (box27686_18_gram382_run64_eq))

def box27686_18_gram382 : Tree 12 := .close 66 0x52b6b573b732b7a8b2a8b265ba93b573a9b8b7a8b375b573b792ba3292a0a940b7a8b2659083b5738091ba81b7a8b193b7838273ba81b3988793b1939783987352739173817353719740b39887a375a392a390a380a387939873a273a341a04140313270a9409840974087a38493a983a073807375a1a4718471a3715371437197417031
private theorem box27686_18_gram382_checked : box27686_18_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram381_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram382_run (by decide +kernel)

private def box27686_18_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram381_right.bind (run row27686Orientation.signs 32 0x61a5a65363526052503190a3527391735371a940974091406320a67587a375a390a360525371a341a041503140313270a940984080a384935273a0738073507387a175a1a47184715371437197417031))).map Grid.toRows)
private def box27686_18_gram383_run0 : Option (Grid 12) := box27686_18_gram383_run0Rows.map Grid.ofRows
private theorem box27686_18_gram383_run0_eq : (box27686_18_gram381_right.bind (run row27686Orientation.signs 32 0x61a5a65363526052503190a3527391735371a940974091406320a67587a375a390a360525371a341a041503140313270a940984080a384935273a0738073507387a175a1a47184715371437197417031)) = box27686_18_gram383_run0 := by decide +kernel

private def box27686_18_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram383_run0.bind (run row27686Orientation.signs 8 0x61a5a65363526052503190a352739173))).map Grid.toRows)
private def box27686_18_gram383_run32 : Option (Grid 12) := box27686_18_gram383_run32Rows.map Grid.ofRows
private theorem box27686_18_gram383_run32_eq : (box27686_18_gram383_run0.bind (run row27686Orientation.signs 8 0x61a5a65363526052503190a352739173)) = box27686_18_gram383_run32 := by decide +kernel

private theorem box27686_18_gram383_run : box27686_18_gram381_right.bind (run row27686Orientation.signs 40 0x61a5a65363526052503190a3527391735371a940974091406320a67587a375a390a360525371a341a041503140313270a940984080a384935273a0738073507387a175a1a47184715371437197417031) = box27686_18_gram383_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a65363526052503190a3527391735371a940974091406320a67587a375a390a360525371a341a041503140313270a940984080a384935273a0738073507387a175a1a47184715371437197417031 box27686_18_gram383_run0_eq (box27686_18_gram383_run32_eq)

private def box27686_18_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram383_run32 0 0 3 7 (-13016360563511) false).map Grid.toRows)
private def box27686_18_gram383_left : Option (Grid 12) := box27686_18_gram383_leftRows.map Grid.ofRows
private theorem box27686_18_gram383_left_eq : splitChild? row27686Orientation.signs box27686_18_gram383_run32 0 0 3 7 (-13016360563511) false = box27686_18_gram383_left := by decide +kernel

private def box27686_18_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram383_run32 0 0 3 7 (-13016360563511) true).map Grid.toRows)
private def box27686_18_gram383_right : Option (Grid 12) := box27686_18_gram383_rightRows.map Grid.ofRows
private theorem box27686_18_gram383_right_eq : splitChild? row27686Orientation.signs box27686_18_gram383_run32 0 0 3 7 (-13016360563511) true = box27686_18_gram383_right := by decide +kernel

private def box27686_18_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram383_left.bind (run row27686Orientation.signs 32 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173a653635276325371a0414031862132a0a940974086b961a587a375a390a3a9839873a2738273527381732173a073a6536352a371537143719731703132709610))).map Grid.toRows)
private def box27686_18_gram384_run0 : Option (Grid 12) := box27686_18_gram384_run0Rows.map Grid.ofRows
private theorem box27686_18_gram384_run0_eq : (box27686_18_gram383_left.bind (run row27686Orientation.signs 32 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173a653635276325371a0414031862132a0a940974086b961a587a375a390a3a9839873a2738273527381732173a073a6536352a371537143719731703132709610)) = box27686_18_gram384_run0 := by decide +kernel

private def box27686_18_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram384_run0.bind (run row27686Orientation.signs 24 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173))).map Grid.toRows)
private def box27686_18_gram384_run32 : Option (Grid 12) := box27686_18_gram384_run32Rows.map Grid.ofRows
private theorem box27686_18_gram384_run32_eq : (box27686_18_gram384_run0.bind (run row27686Orientation.signs 24 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173)) = box27686_18_gram384_run32 := by decide +kernel

private theorem box27686_18_gram384_run : box27686_18_gram383_left.bind (run row27686Orientation.signs 56 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173a653635276325371a0414031862132a0a940974086b961a587a375a390a3a9839873a2738273527381732173a073a6536352a371537143719731703132709610) = box27686_18_gram384_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173a653635276325371a0414031862132a0a940974086b961a587a375a390a3a9839873a2738273527381732173a073a6536352a371537143719731703132709610 box27686_18_gram384_run0_eq (box27686_18_gram384_run32_eq)

def box27686_18_gram384 : Tree 12 := .close 56 0x926596739573769295626352962192a032a0a94097409140961096b863b8b39861a592a397839873a273527391732173a653635276325371a0414031862132a0a940974086b961a587a375a390a3a9839873a2738273527381732173a073a6536352a371537143719731703132709610
private theorem box27686_18_gram384_checked : box27686_18_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram384_run (by decide +kernel)

private def box27686_18_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram383_right.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691962192a0961096b861a592a390a398739573a2735273917321736052a051a62186213270a940974086b961a59873a2738273527381732173a0735073a653a37163715371703132709610))).map Grid.toRows)
private def box27686_18_gram385_run0 : Option (Grid 12) := box27686_18_gram385_run0Rows.map Grid.ofRows
private theorem box27686_18_gram385_run0_eq : (box27686_18_gram383_right.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691962192a0961096b861a592a390a398739573a2735273917321736052a051a62186213270a940974086b961a59873a2738273527381732173a0735073a653a37163715371703132709610)) = box27686_18_gram385_run0 := by decide +kernel

private def box27686_18_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram385_run0.bind (run row27686Orientation.signs 12 0x9265967397537692956263527691962192a0961096b861a5))).map Grid.toRows)
private def box27686_18_gram385_run32 : Option (Grid 12) := box27686_18_gram385_run32Rows.map Grid.ofRows
private theorem box27686_18_gram385_run32_eq : (box27686_18_gram385_run0.bind (run row27686Orientation.signs 12 0x9265967397537692956263527691962192a0961096b861a5)) = box27686_18_gram385_run32 := by decide +kernel

private theorem box27686_18_gram385_run : box27686_18_gram383_right.bind (run row27686Orientation.signs 44 0x9265967397537692956263527691962192a0961096b861a592a390a398739573a2735273917321736052a051a62186213270a940974086b961a59873a2738273527381732173a0735073a653a37163715371703132709610) = box27686_18_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9265967397537692956263527691962192a0961096b861a592a390a398739573a2735273917321736052a051a62186213270a940974086b961a59873a2738273527381732173a0735073a653a37163715371703132709610 box27686_18_gram385_run0_eq (box27686_18_gram385_run32_eq)

def box27686_18_gram385 : Tree 12 := .close 44 0x9265967397537692956263527691962192a0961096b861a592a390a398739573a2735273917321736052a051a62186213270a940974086b961a59873a2738273527381732173a0735073a653a37163715371703132709610
private theorem box27686_18_gram385_checked : box27686_18_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram385_run (by decide +kernel)

def box27686_18_gram383 : Tree 12 := .split 40 0x61a5a65363526052503190a3527391735371a940974091406320a67587a375a390a360525371a341a041503140313270a940984080a384935273a0738073507387a175a1a47184715371437197417031 3 7 (-13016360563511) box27686_18_gram384 box27686_18_gram385
private theorem box27686_18_gram383_checked : box27686_18_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram383_run box27686_18_gram383_left_eq box27686_18_gram383_right_eq box27686_18_gram384_checked box27686_18_gram385_checked

def box27686_18_gram381 : Tree 12 := .split 10 0x87a3a341a04184a798a387a387a175a1a471a371 1 7 (-103808708221116) box27686_18_gram382 box27686_18_gram383
private theorem box27686_18_gram381_checked : box27686_18_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram373_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram381_run box27686_18_gram381_left_eq box27686_18_gram381_right_eq box27686_18_gram382_checked box27686_18_gram383_checked

def box27686_18_gram373 : Tree 12 := .split 5 0x3270a940a073a3717031 1 10 (149803737569230) box27686_18_gram374 box27686_18_gram381
private theorem box27686_18_gram373_checked : box27686_18_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram373_run box27686_18_gram373_left_eq box27686_18_gram373_right_eq box27686_18_gram374_checked box27686_18_gram381_checked

def box27686_18_gram365 : Tree 12 := .split 0 0x0 3 7 (-18970789882913) box27686_18_gram366 box27686_18_gram373
theorem box27686_18_gram365_checked : box27686_18_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram365_run box27686_18_gram365_left_eq box27686_18_gram365_right_eq box27686_18_gram366_checked box27686_18_gram373_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27959_10_start : Option (Grid 12) := box27959_10_startRows.map Grid.ofRows
private theorem box27959_10_start_eq : (some (angleStart row27959Pattern row27959Cuts (209329421742506, 209698857649439))) = box27959_10_start := by decide +kernel

private def box27959_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_start.bind (run row27959Orientation.signs 8 0x4350321050212150a184847173518541))).map Grid.toRows)
private def box27959_10_gram0_run0 : Option (Grid 12) := box27959_10_gram0_run0Rows.map Grid.ofRows
private theorem box27959_10_gram0_run0_eq : (box27959_10_start.bind (run row27959Orientation.signs 8 0x4350321050212150a184847173518541)) = box27959_10_gram0_run0 := by decide +kernel

private theorem box27959_10_gram0_run : box27959_10_start.bind (run row27959Orientation.signs 8 0x4350321050212150a184847173518541) = box27959_10_gram0_run0 :=
  box27959_10_gram0_run0_eq

private def box27959_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram0_run0 0 0 3 7 (100314087758202) false).map Grid.toRows)
private def box27959_10_gram0_left : Option (Grid 12) := box27959_10_gram0_leftRows.map Grid.ofRows
private theorem box27959_10_gram0_left_eq : splitChild? row27959Orientation.signs box27959_10_gram0_run0 0 0 3 7 (100314087758202) false = box27959_10_gram0_left := by decide +kernel

private def box27959_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram0_run0 0 0 3 7 (100314087758202) true).map Grid.toRows)
private def box27959_10_gram0_right : Option (Grid 12) := box27959_10_gram0_rightRows.map Grid.ofRows
private theorem box27959_10_gram0_right_eq : splitChild? row27959Orientation.signs box27959_10_gram0_run0 0 0 3 7 (100314087758202) true = box27959_10_gram0_right := by decide +kernel

private theorem box27959_10_gram1_run : box27959_10_gram0_left.bind (run row27959Orientation.signs 0 0x0) = box27959_10_gram0_left :=
  run_from_zero row27959Orientation.signs 0 box27959_10_gram0_left

private def box27959_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram0_left 0 0 3 7 (65095229855902) false).map Grid.toRows)
private def box27959_10_gram1_left : Option (Grid 12) := box27959_10_gram1_leftRows.map Grid.ofRows
private theorem box27959_10_gram1_left_eq : splitChild? row27959Orientation.signs box27959_10_gram0_left 0 0 3 7 (65095229855902) false = box27959_10_gram1_left := by decide +kernel

private def box27959_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram0_left 0 0 3 7 (65095229855902) true).map Grid.toRows)
private def box27959_10_gram1_right : Option (Grid 12) := box27959_10_gram1_rightRows.map Grid.ofRows
private theorem box27959_10_gram1_right_eq : splitChild? row27959Orientation.signs box27959_10_gram0_left 0 0 3 7 (65095229855902) true = box27959_10_gram1_right := by decide +kernel

private def box27959_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram1_left.bind (run row27959Orientation.signs 12 0x9781917397819173923091434371a0413270437597837031))).map Grid.toRows)
private def box27959_10_gram2_run0 : Option (Grid 12) := box27959_10_gram2_run0Rows.map Grid.ofRows
private theorem box27959_10_gram2_run0_eq : (box27959_10_gram1_left.bind (run row27959Orientation.signs 12 0x9781917397819173923091434371a0413270437597837031)) = box27959_10_gram2_run0 := by decide +kernel

private theorem box27959_10_gram2_run : box27959_10_gram1_left.bind (run row27959Orientation.signs 12 0x9781917397819173923091434371a0413270437597837031) = box27959_10_gram2_run0 :=
  box27959_10_gram2_run0_eq

private def box27959_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram2_run0 0 0 3 7 (47485800904752) false).map Grid.toRows)
private def box27959_10_gram2_left : Option (Grid 12) := box27959_10_gram2_leftRows.map Grid.ofRows
private theorem box27959_10_gram2_left_eq : splitChild? row27959Orientation.signs box27959_10_gram2_run0 0 0 3 7 (47485800904752) false = box27959_10_gram2_left := by decide +kernel

private def box27959_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram2_run0 0 0 3 7 (47485800904752) true).map Grid.toRows)
private def box27959_10_gram2_right : Option (Grid 12) := box27959_10_gram2_rightRows.map Grid.ofRows
private theorem box27959_10_gram2_right_eq : splitChild? row27959Orientation.signs box27959_10_gram2_run0 0 0 3 7 (47485800904752) true = box27959_10_gram2_right := by decide +kernel

private def box27959_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram2_left.bind (run row27959Orientation.signs 32 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273ba53b753a253a053a352a05297813250b397a2b6b27352739173ba53b753a25397815341504140313270b397a384a0849783917381738073b753537143717031))).map Grid.toRows)
private def box27959_10_gram3_run0 : Option (Grid 12) := box27959_10_gram3_run0Rows.map Grid.ofRows
private theorem box27959_10_gram3_run0_eq : (box27959_10_gram2_left.bind (run row27959Orientation.signs 32 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273ba53b753a253a053a352a05297813250b397a2b6b27352739173ba53b753a25397815341504140313270b397a384a0849783917381738073b753537143717031)) = box27959_10_gram3_run0 := by decide +kernel

private def box27959_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram3_run0.bind (run row27959Orientation.signs 14 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273))).map Grid.toRows)
private def box27959_10_gram3_run32 : Option (Grid 12) := box27959_10_gram3_run32Rows.map Grid.ofRows
private theorem box27959_10_gram3_run32_eq : (box27959_10_gram3_run0.bind (run row27959Orientation.signs 14 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273)) = box27959_10_gram3_run32 := by decide +kernel

private theorem box27959_10_gram3_run : box27959_10_gram2_left.bind (run row27959Orientation.signs 46 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273ba53b753a253a053a352a05297813250b397a2b6b27352739173ba53b753a25397815341504140313270b397a384a0849783917381738073b753537143717031) = box27959_10_gram3_run32 :=
  run_from_eq row27959Orientation.signs 32 14 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273ba53b753a253a053a352a05297813250b397a2b6b27352739173ba53b753a25397815341504140313270b397a384a0849783917381738073b753537143717031 box27959_10_gram3_run0_eq (box27959_10_gram3_run32_eq)

def box27959_10_gram3 : Tree 12 := .close 46 0xb2a6b273ba53b753a253a352b7323250a540b397a2b6b2a6b2735273ba53b753a253a053a352a05297813250b397a2b6b27352739173ba53b753a25397815341504140313270b397a384a0849783917381738073b753537143717031
private theorem box27959_10_gram3_checked : box27959_10_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27959_10_gram3_run (by decide +kernel)

private def box27959_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram2_right.bind (run row27959Orientation.signs 32 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397a2b692b6b47596b4a784a184a084b2739273527391732173ba53b753b253a053a3529471847153414031327097839083527381738073a2535371437150717031))).map Grid.toRows)
private def box27959_10_gram4_run0 : Option (Grid 12) := box27959_10_gram4_run0Rows.map Grid.ofRows
private theorem box27959_10_gram4_run0_eq : (box27959_10_gram2_right.bind (run row27959Orientation.signs 32 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397a2b692b6b47596b4a784a184a084b2739273527391732173ba53b753b253a053a3529471847153414031327097839083527381738073a2535371437150717031)) = box27959_10_gram4_run0 := by decide +kernel

private def box27959_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram4_run0.bind (run row27959Orientation.signs 32 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397))).map Grid.toRows)
private def box27959_10_gram4_run32 : Option (Grid 12) := box27959_10_gram4_run32Rows.map Grid.ofRows
private theorem box27959_10_gram4_run32_eq : (box27959_10_gram4_run0.bind (run row27959Orientation.signs 32 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397)) = box27959_10_gram4_run32 := by decide +kernel

private def box27959_10_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram4_run32.bind (run row27959Orientation.signs 9 0xa720a2b9a2b6b2a6a094ba74a793b273b753))).map Grid.toRows)
private def box27959_10_gram4_run64 : Option (Grid 12) := box27959_10_gram4_run64Rows.map Grid.ofRows
private theorem box27959_10_gram4_run64_eq : (box27959_10_gram4_run32.bind (run row27959Orientation.signs 9 0xa720a2b9a2b6b2a6a094ba74a793b273b753)) = box27959_10_gram4_run64 := by decide +kernel

private theorem box27959_10_gram4_run : box27959_10_gram2_right.bind (run row27959Orientation.signs 73 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397a2b692b6b47596b4a784a184a084b2739273527391732173ba53b753b253a053a3529471847153414031327097839083527381738073a2535371437150717031) = box27959_10_gram4_run64 :=
  run_from_eq row27959Orientation.signs 32 41 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397a2b692b6b47596b4a784a184a084b2739273527391732173ba53b753b253a053a3529471847153414031327097839083527381738073a2535371437150717031 box27959_10_gram4_run0_eq (run_from_eq row27959Orientation.signs 32 9 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397 box27959_10_gram4_run32_eq (box27959_10_gram4_run64_eq))

def box27959_10_gram4 : Tree 12 := .close 73 0xa720a2b9a2b6b2a6a094ba74a793b273b753a072a352a29194a0a740a540b397a2b6ba74a174a793b273b753a352a052a291a740b397a2b692b6b2a6b47596b4ba74a793b273b753a352a052a2919471b397a2b692b6b47596b4a784a184a084b2739273527391732173ba53b753b253a053a3529471847153414031327097839083527381738073a2535371437150717031
private theorem box27959_10_gram4_checked : box27959_10_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27959_10_gram4_run (by decide +kernel)

def box27959_10_gram2 : Tree 12 := .split 12 0x9781917397819173923091434371a0413270437597837031 3 7 (47485800904752) box27959_10_gram3 box27959_10_gram4
private theorem box27959_10_gram2_checked : box27959_10_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27959_10_gram2_run box27959_10_gram2_left_eq box27959_10_gram2_right_eq box27959_10_gram3_checked box27959_10_gram4_checked

private def box27959_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram1_right.bind (run row27959Orientation.signs 8 0x82719230321090732130978332717031))).map Grid.toRows)
private def box27959_10_gram5_run0 : Option (Grid 12) := box27959_10_gram5_run0Rows.map Grid.ofRows
private theorem box27959_10_gram5_run0_eq : (box27959_10_gram1_right.bind (run row27959Orientation.signs 8 0x82719230321090732130978332717031)) = box27959_10_gram5_run0 := by decide +kernel

private theorem box27959_10_gram5_run : box27959_10_gram1_right.bind (run row27959Orientation.signs 8 0x82719230321090732130978332717031) = box27959_10_gram5_run0 :=
  box27959_10_gram5_run0_eq

private def box27959_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram5_run0 0 0 3 7 (82704658807052) false).map Grid.toRows)
private def box27959_10_gram5_left : Option (Grid 12) := box27959_10_gram5_leftRows.map Grid.ofRows
private theorem box27959_10_gram5_left_eq : splitChild? row27959Orientation.signs box27959_10_gram5_run0 0 0 3 7 (82704658807052) false = box27959_10_gram5_left := by decide +kernel

private def box27959_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_10_gram5_run0 0 0 3 7 (82704658807052) true).map Grid.toRows)
private def box27959_10_gram5_right : Option (Grid 12) := box27959_10_gram5_rightRows.map Grid.ofRows
private theorem box27959_10_gram5_right_eq : splitChild? row27959Orientation.signs box27959_10_gram5_run0 0 0 3 7 (82704658807052) true = box27959_10_gram5_right := by decide +kernel

private def box27959_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram5_left.bind (run row27959Orientation.signs 32 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b692b6b2a6a39596b4ba74a574b253a791a28194715287a784a184957392738273917321739073b7538571847153413270b47597838173b7534253537143717031))).map Grid.toRows)
private def box27959_10_gram6_run0 : Option (Grid 12) := box27959_10_gram6_run0Rows.map Grid.ofRows
private theorem box27959_10_gram6_run0_eq : (box27959_10_gram5_left.bind (run row27959Orientation.signs 32 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b692b6b2a6a39596b4ba74a574b253a791a28194715287a784a184957392738273917321739073b7538571847153413270b47597838173b7534253537143717031)) = box27959_10_gram6_run0 := by decide +kernel

private def box27959_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram6_run0.bind (run row27959Orientation.signs 15 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b6))).map Grid.toRows)
private def box27959_10_gram6_run32 : Option (Grid 12) := box27959_10_gram6_run32Rows.map Grid.ofRows
private theorem box27959_10_gram6_run32_eq : (box27959_10_gram6_run0.bind (run row27959Orientation.signs 15 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b6)) = box27959_10_gram6_run32 := by decide +kernel

private theorem box27959_10_gram6_run : box27959_10_gram5_left.bind (run row27959Orientation.signs 47 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b692b6b2a6a39596b4ba74a574b253a791a28194715287a784a184957392738273917321739073b7538571847153413270b47597838173b7534253537143717031) = box27959_10_gram6_run32 :=
  run_from_eq row27959Orientation.signs 32 15 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b692b6b2a6a39596b4ba74a574b253a791a28194715287a784a184957392738273917321739073b7538571847153413270b47597838173b7534253537143717031 box27959_10_gram6_run0_eq (box27959_10_gram6_run32_eq)

def box27959_10_gram6 : Tree 12 := .close 47 0x21a992b7a2b692b6b2a6a274a174a793ba53ba62a352a28142712190a2b692b6b2a6a39596b4ba74a574b253a791a28194715287a784a184957392738273917321739073b7538571847153413270b47597838173b7534253537143717031
private theorem box27959_10_gram6_checked : box27959_10_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27959_10_gram6_run (by decide +kernel)

private def box27959_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram5_right.bind (run row27959Orientation.signs 32 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210a2b6ba53b253a352a2818271527121303210b397a395a574b753a79121303210b397a784a184957391738471534121303210978381732173b753537143713271))).map Grid.toRows)
private def box27959_10_gram7_run0 : Option (Grid 12) := box27959_10_gram7_run0Rows.map Grid.ofRows
private theorem box27959_10_gram7_run0_eq : (box27959_10_gram5_right.bind (run row27959Orientation.signs 32 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210a2b6ba53b253a352a2818271527121303210b397a395a574b753a79121303210b397a784a184957391738471534121303210978381732173b753537143713271)) = box27959_10_gram7_run0 := by decide +kernel

private def box27959_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram7_run0.bind (run row27959Orientation.signs 19 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210))).map Grid.toRows)
private def box27959_10_gram7_run32 : Option (Grid 12) := box27959_10_gram7_run32Rows.map Grid.ofRows
private theorem box27959_10_gram7_run32_eq : (box27959_10_gram7_run0.bind (run row27959Orientation.signs 19 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210)) = box27959_10_gram7_run32 := by decide +kernel

private theorem box27959_10_gram7_run : box27959_10_gram5_right.bind (run row27959Orientation.signs 51 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210a2b6ba53b253a352a2818271527121303210b397a395a574b753a79121303210b397a784a184957391738471534121303210978381732173b753537143713271) = box27959_10_gram7_run32 :=
  run_from_eq row27959Orientation.signs 32 19 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210a2b6ba53b253a352a2818271527121303210b397a395a574b753a79121303210b397a784a184957391738471534121303210978381732173b753537143713271 box27959_10_gram7_run0_eq (box27959_10_gram7_run32_eq)

def box27959_10_gram7 : Tree 12 := .close 51 0xa1929172927121303297a2b692a5a574a174a7939273ba53b253a253a543a352a72121303210a2b6ba53b253a352a2818271527121303210b397a395a574b753a79121303210b397a784a184957391738471534121303210978381732173b753537143713271
private theorem box27959_10_gram7_checked : box27959_10_gram7.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27959_10_gram7_run (by decide +kernel)

def box27959_10_gram5 : Tree 12 := .split 8 0x82719230321090732130978332717031 3 7 (82704658807052) box27959_10_gram6 box27959_10_gram7
private theorem box27959_10_gram5_checked : box27959_10_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_10_gram5_run box27959_10_gram5_left_eq box27959_10_gram5_right_eq box27959_10_gram6_checked box27959_10_gram7_checked

def box27959_10_gram1 : Tree 12 := .split 0 0x0 3 7 (65095229855902) box27959_10_gram2 box27959_10_gram5
private theorem box27959_10_gram1_checked : box27959_10_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_10_gram1_run box27959_10_gram1_left_eq box27959_10_gram1_right_eq box27959_10_gram2_checked box27959_10_gram5_checked

private def box27959_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram0_right.bind (run row27959Orientation.signs 32 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a742537152714271a340213032107398b397b475a284a084b79397838073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271))).map Grid.toRows)
private def box27959_10_gram8_run0 : Option (Grid 12) := box27959_10_gram8_run0Rows.map Grid.ofRows
private theorem box27959_10_gram8_run0_eq : (box27959_10_gram0_right.bind (run row27959Orientation.signs 32 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a742537152714271a340213032107398b397b475a284a084b79397838073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271)) = box27959_10_gram8_run0 := by decide +kernel

private def box27959_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_10_gram8_run0.bind (run row27959Orientation.signs 16 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a74253715271))).map Grid.toRows)
private def box27959_10_gram8_run32 : Option (Grid 12) := box27959_10_gram8_run32Rows.map Grid.ofRows
private theorem box27959_10_gram8_run32_eq : (box27959_10_gram8_run0.bind (run row27959Orientation.signs 16 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a74253715271)) = box27959_10_gram8_run32 := by decide +kernel

private theorem box27959_10_gram8_run : box27959_10_gram0_right.bind (run row27959Orientation.signs 48 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a742537152714271a340213032107398b397b475a284a084b79397838073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271) = box27959_10_gram8_run32 :=
  run_from_eq row27959Orientation.signs 32 16 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a742537152714271a340213032107398b397b475a284a084b79397838073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271 box27959_10_gram8_run0_eq (box27959_10_gram8_run32_eq)

def box27959_10_gram8 : Tree 12 := .close 48 0xa2b6a295ba74a574b793a7939783928395738273b753b253a352a742537152714271a340213032107398b397b475a284a084b79397838073a0626052a2818271527142714251705140517031502121303210739897832173b753504343713271
private theorem box27959_10_gram8_checked : box27959_10_gram8.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_10_gram8_run (by decide +kernel)

def box27959_10_gram0 : Tree 12 := .split 8 0x4350321050212150a184847173518541 3 7 (100314087758202) box27959_10_gram1 box27959_10_gram8
private theorem box27959_10_gram0_checked : box27959_10_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_10_start = true :=
  Tree.checkToFrom_split_eq box27959_10_gram0_run box27959_10_gram0_left_eq box27959_10_gram0_right_eq box27959_10_gram1_checked box27959_10_gram8_checked

def box27959_10 : CoherenceTree 12 := .box box27959_10_gram0

theorem box27959_10_checked : box27959_10.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27959_10_gram0)
    box27959_10_start_eq box27959_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box14472_10_start : Option (Grid 12) := box14472_10_startRows.map Grid.ofRows
private theorem box14472_10_start_eq : (some (angleStart row14472Pattern row14472Cuts (208590549928640, 208959985835573))) = box14472_10_start := by decide +kernel

private def box14472_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_start.bind (run row14472Orientation.signs 9 0x3210b04121303210b197a093867321303210))).map Grid.toRows)
private def box14472_10_gram0_run0 : Option (Grid 12) := box14472_10_gram0_run0Rows.map Grid.ofRows
private theorem box14472_10_gram0_run0_eq : (box14472_10_start.bind (run row14472Orientation.signs 9 0x3210b04121303210b197a093867321303210)) = box14472_10_gram0_run0 := by decide +kernel

private theorem box14472_10_gram0_run : box14472_10_start.bind (run row14472Orientation.signs 9 0x3210b04121303210b197a093867321303210) = box14472_10_gram0_run0 :=
  box14472_10_gram0_run0_eq

private def box14472_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram0_run0 0 0 3 4 (86397996584704) false).map Grid.toRows)
private def box14472_10_gram0_left : Option (Grid 12) := box14472_10_gram0_leftRows.map Grid.ofRows
private theorem box14472_10_gram0_left_eq : splitChild? row14472Orientation.signs box14472_10_gram0_run0 0 0 3 4 (86397996584704) false = box14472_10_gram0_left := by decide +kernel

private def box14472_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram0_run0 0 0 3 4 (86397996584704) true).map Grid.toRows)
private def box14472_10_gram0_right : Option (Grid 12) := box14472_10_gram0_rightRows.map Grid.ofRows
private theorem box14472_10_gram0_right_eq : splitChild? row14472Orientation.signs box14472_10_gram0_run0 0 0 3 4 (86397996584704) true = box14472_10_gram0_right := by decide +kernel

private def box14472_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram0_left.bind (run row14472Orientation.signs 24 0xa09460844081b840421086a9b09781937483a84391439043804343814081a2318490a19481939143904380434081a341))).map Grid.toRows)
private def box14472_10_gram1_run0 : Option (Grid 12) := box14472_10_gram1_run0Rows.map Grid.ofRows
private theorem box14472_10_gram1_run0_eq : (box14472_10_gram0_left.bind (run row14472Orientation.signs 24 0xa09460844081b840421086a9b09781937483a84391439043804343814081a2318490a19481939143904380434081a341)) = box14472_10_gram1_run0 := by decide +kernel

private theorem box14472_10_gram1_run : box14472_10_gram0_left.bind (run row14472Orientation.signs 24 0xa09460844081b840421086a9b09781937483a84391439043804343814081a2318490a19481939143904380434081a341) = box14472_10_gram1_run0 :=
  box14472_10_gram1_run0_eq

private def box14472_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram1_run0 0 0 7 9 (53167862961415) false).map Grid.toRows)
private def box14472_10_gram1_left : Option (Grid 12) := box14472_10_gram1_leftRows.map Grid.ofRows
private theorem box14472_10_gram1_left_eq : splitChild? row14472Orientation.signs box14472_10_gram1_run0 0 0 7 9 (53167862961415) false = box14472_10_gram1_left := by decide +kernel

private def box14472_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram1_run0 0 0 7 9 (53167862961415) true).map Grid.toRows)
private def box14472_10_gram1_right : Option (Grid 12) := box14472_10_gram1_rightRows.map Grid.ofRows
private theorem box14472_10_gram1_right_eq : splitChild? row14472Orientation.signs box14472_10_gram1_run0 0 0 7 9 (53167862961415) true = box14472_10_gram1_right := by decide +kernel

private def box14472_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram1_left.bind (run row14472Orientation.signs 9 0xa062a2312130321021a3324042b0b0977093))).map Grid.toRows)
private def box14472_10_gram2_run0 : Option (Grid 12) := box14472_10_gram2_run0Rows.map Grid.ofRows
private theorem box14472_10_gram2_run0_eq : (box14472_10_gram1_left.bind (run row14472Orientation.signs 9 0xa062a2312130321021a3324042b0b0977093)) = box14472_10_gram2_run0 := by decide +kernel

private theorem box14472_10_gram2_run : box14472_10_gram1_left.bind (run row14472Orientation.signs 9 0xa062a2312130321021a3324042b0b0977093) = box14472_10_gram2_run0 :=
  box14472_10_gram2_run0_eq

def box14472_10_gram2 : Tree 12 := .close 9 0xa062a2312130321021a3324042b0b0977093
private theorem box14472_10_gram2_checked : box14472_10_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_10_gram2_run (by decide +kernel)

private def box14472_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram1_right.bind (run row14472Orientation.signs 11 0xa062a231324042a66084648086b7b697608486748793))).map Grid.toRows)
private def box14472_10_gram3_run0 : Option (Grid 12) := box14472_10_gram3_run0Rows.map Grid.ofRows
private theorem box14472_10_gram3_run0_eq : (box14472_10_gram1_right.bind (run row14472Orientation.signs 11 0xa062a231324042a66084648086b7b697608486748793)) = box14472_10_gram3_run0 := by decide +kernel

private theorem box14472_10_gram3_run : box14472_10_gram1_right.bind (run row14472Orientation.signs 11 0xa062a231324042a66084648086b7b697608486748793) = box14472_10_gram3_run0 :=
  box14472_10_gram3_run0_eq

def box14472_10_gram3 : Tree 12 := .close 11 0xa062a231324042a66084648086b7b697608486748793
private theorem box14472_10_gram3_checked : box14472_10_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_10_gram3_run (by decide +kernel)

def box14472_10_gram1 : Tree 12 := .split 24 0xa09460844081b840421086a9b09781937483a84391439043804343814081a2318490a19481939143904380434081a341 7 9 (53167862961415) box14472_10_gram2 box14472_10_gram3
private theorem box14472_10_gram1_checked : box14472_10_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_10_gram1_run box14472_10_gram1_left_eq box14472_10_gram1_right_eq box14472_10_gram2_checked box14472_10_gram3_checked

private def box14472_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram0_right.bind (run row14472Orientation.signs 25 0x86a98193a8439143b04380434310408181939143804343104081849081939143804343104031431040314310403143104031))).map Grid.toRows)
private def box14472_10_gram4_run0 : Option (Grid 12) := box14472_10_gram4_run0Rows.map Grid.ofRows
private theorem box14472_10_gram4_run0_eq : (box14472_10_gram0_right.bind (run row14472Orientation.signs 25 0x86a98193a8439143b04380434310408181939143804343104081849081939143804343104031431040314310403143104031)) = box14472_10_gram4_run0 := by decide +kernel

private theorem box14472_10_gram4_run : box14472_10_gram0_right.bind (run row14472Orientation.signs 25 0x86a98193a8439143b04380434310408181939143804343104081849081939143804343104031431040314310403143104031) = box14472_10_gram4_run0 :=
  box14472_10_gram4_run0_eq

private def box14472_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram4_run0 0 0 7 9 (53167862961415) false).map Grid.toRows)
private def box14472_10_gram4_left : Option (Grid 12) := box14472_10_gram4_leftRows.map Grid.ofRows
private theorem box14472_10_gram4_left_eq : splitChild? row14472Orientation.signs box14472_10_gram4_run0 0 0 7 9 (53167862961415) false = box14472_10_gram4_left := by decide +kernel

private def box14472_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_10_gram4_run0 0 0 7 9 (53167862961415) true).map Grid.toRows)
private def box14472_10_gram4_right : Option (Grid 12) := box14472_10_gram4_rightRows.map Grid.ofRows
private theorem box14472_10_gram4_right_eq : splitChild? row14472Orientation.signs box14472_10_gram4_run0 0 0 7 9 (53167862961415) true = box14472_10_gram4_right := by decide +kernel

private def box14472_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a09421a360724081213072a68193a783a843a23132404210a394a19442b0b097879370939173))).map Grid.toRows)
private def box14472_10_gram5_run0 : Option (Grid 12) := box14472_10_gram5_run0Rows.map Grid.ofRows
private theorem box14472_10_gram5_run0_eq : (box14472_10_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a09421a360724081213072a68193a783a843a23132404210a394a19442b0b097879370939173)) = box14472_10_gram5_run0 := by decide +kernel

private theorem box14472_10_gram5_run : box14472_10_gram4_left.bind (run row14472Orientation.signs 23 0xa062a23121303210a09421a360724081213072a68193a783a843a23132404210a394a19442b0b097879370939173) = box14472_10_gram5_run0 :=
  box14472_10_gram5_run0_eq

def box14472_10_gram5 : Tree 12 := .close 23 0xa062a23121303210a09421a360724081213072a68193a783a843a23132404210a394a19442b0b097879370939173
private theorem box14472_10_gram5_checked : box14472_10_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_10_gram5_run (by decide +kernel)

private def box14472_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram4_right.bind (run row14472Orientation.signs 32 0xa062a23132404310421042a6a09460844081a2318490648086a964a986b796a4a394a19460848193a8439143804384906480b840431086b7b697b097608486748793749340818490b840))).map Grid.toRows)
private def box14472_10_gram6_run0 : Option (Grid 12) := box14472_10_gram6_run0Rows.map Grid.ofRows
private theorem box14472_10_gram6_run0_eq : (box14472_10_gram4_right.bind (run row14472Orientation.signs 32 0xa062a23132404310421042a6a09460844081a2318490648086a964a986b796a4a394a19460848193a8439143804384906480b840431086b7b697b097608486748793749340818490b840)) = box14472_10_gram6_run0 := by decide +kernel

private def box14472_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_10_gram6_run0.bind (run row14472Orientation.signs 5 0xa062a231324043104210))).map Grid.toRows)
private def box14472_10_gram6_run32 : Option (Grid 12) := box14472_10_gram6_run32Rows.map Grid.ofRows
private theorem box14472_10_gram6_run32_eq : (box14472_10_gram6_run0.bind (run row14472Orientation.signs 5 0xa062a231324043104210)) = box14472_10_gram6_run32 := by decide +kernel

private theorem box14472_10_gram6_run : box14472_10_gram4_right.bind (run row14472Orientation.signs 37 0xa062a23132404310421042a6a09460844081a2318490648086a964a986b796a4a394a19460848193a8439143804384906480b840431086b7b697b097608486748793749340818490b840) = box14472_10_gram6_run32 :=
  run_from_eq row14472Orientation.signs 32 5 0xa062a23132404310421042a6a09460844081a2318490648086a964a986b796a4a394a19460848193a8439143804384906480b840431086b7b697b097608486748793749340818490b840 box14472_10_gram6_run0_eq (box14472_10_gram6_run32_eq)

def box14472_10_gram6 : Tree 12 := .close 37 0xa062a23132404310421042a6a09460844081a2318490648086a964a986b796a4a394a19460848193a8439143804384906480b840431086b7b697b097608486748793749340818490b840
private theorem box14472_10_gram6_checked : box14472_10_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_10_gram6_run (by decide +kernel)

def box14472_10_gram4 : Tree 12 := .split 25 0x86a98193a8439143b04380434310408181939143804343104081849081939143804343104031431040314310403143104031 7 9 (53167862961415) box14472_10_gram5 box14472_10_gram6
private theorem box14472_10_gram4_checked : box14472_10_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_10_gram4_run box14472_10_gram4_left_eq box14472_10_gram4_right_eq box14472_10_gram5_checked box14472_10_gram6_checked

def box14472_10_gram0 : Tree 12 := .split 9 0x3210b04121303210b197a093867321303210 3 4 (86397996584704) box14472_10_gram1 box14472_10_gram4
private theorem box14472_10_gram0_checked : box14472_10_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_10_start = true :=
  Tree.checkToFrom_split_eq box14472_10_gram0_run box14472_10_gram0_left_eq box14472_10_gram0_right_eq box14472_10_gram1_checked box14472_10_gram4_checked

def box14472_10 : CoherenceTree 12 := .box box14472_10_gram0

theorem box14472_10_checked : box14472_10.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14472_10_gram0)
    box14472_10_start_eq box14472_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

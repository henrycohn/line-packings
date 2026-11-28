module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box28423_6_start : Option (Grid 12) := box28423_6_startRows.map Grid.ofRows
private theorem box28423_6_start_eq : (some (angleStart row28423Pattern row28423Cuts (208959985835573, 209329421742506))) = box28423_6_start := by decide +kernel

private def box28423_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_start.bind (run row28423Orientation.signs 23 0x21809276a194a974b46361437692829071907480a69764974297927671846193b093b4838143a043904380437692))).map Grid.toRows)
private def box28423_6_gram0_run0 : Option (Grid 12) := box28423_6_gram0_run0Rows.map Grid.ofRows
private theorem box28423_6_gram0_run0_eq : (box28423_6_start.bind (run row28423Orientation.signs 23 0x21809276a194a974b46361437692829071907480a69764974297927671846193b093b4838143a043904380437692)) = box28423_6_gram0_run0 := by decide +kernel

private theorem box28423_6_gram0_run : box28423_6_start.bind (run row28423Orientation.signs 23 0x21809276a194a974b46361437692829071907480a69764974297927671846193b093b4838143a043904380437692) = box28423_6_gram0_run0 :=
  box28423_6_gram0_run0_eq

private def box28423_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_6_gram0_run0 0 0 10 11 (148299555087141) false).map Grid.toRows)
private def box28423_6_gram0_left : Option (Grid 12) := box28423_6_gram0_leftRows.map Grid.ofRows
private theorem box28423_6_gram0_left_eq : splitChild? row28423Orientation.signs box28423_6_gram0_run0 0 0 10 11 (148299555087141) false = box28423_6_gram0_left := by decide +kernel

private def box28423_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_6_gram0_run0 0 0 10 11 (148299555087141) true).map Grid.toRows)
private def box28423_6_gram0_right : Option (Grid 12) := box28423_6_gram0_rightRows.map Grid.ofRows
private theorem box28423_6_gram0_right_eq : splitChild? row28423Orientation.signs box28423_6_gram0_run0 0 0 10 11 (148299555087141) true = box28423_6_gram0_right := by decide +kernel

private def box28423_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram0_left.bind (run row28423Orientation.signs 8 0x5261a84165b365a3b098a6b3b9a3ba53))).map Grid.toRows)
private def box28423_6_gram1_run0 : Option (Grid 12) := box28423_6_gram1_run0Rows.map Grid.ofRows
private theorem box28423_6_gram1_run0_eq : (box28423_6_gram0_left.bind (run row28423Orientation.signs 8 0x5261a84165b365a3b098a6b3b9a3ba53)) = box28423_6_gram1_run0 := by decide +kernel

private theorem box28423_6_gram1_run : box28423_6_gram0_left.bind (run row28423Orientation.signs 8 0x5261a84165b365a3b098a6b3b9a3ba53) = box28423_6_gram1_run0 :=
  box28423_6_gram1_run0_eq

private def box28423_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_6_gram1_run0 0 0 1 7 (-48858359049793) false).map Grid.toRows)
private def box28423_6_gram1_left : Option (Grid 12) := box28423_6_gram1_leftRows.map Grid.ofRows
private theorem box28423_6_gram1_left_eq : splitChild? row28423Orientation.signs box28423_6_gram1_run0 0 0 1 7 (-48858359049793) false = box28423_6_gram1_left := by decide +kernel

private def box28423_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_6_gram1_run0 0 0 1 7 (-48858359049793) true).map Grid.toRows)
private def box28423_6_gram1_right : Option (Grid 12) := box28423_6_gram1_rightRows.map Grid.ofRows
private theorem box28423_6_gram1_right_eq : splitChild? row28423Orientation.signs box28423_6_gram1_run0 0 0 1 7 (-48858359049793) true = box28423_6_gram1_right := by decide +kernel

private def box28423_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram1_left.bind (run row28423Orientation.signs 9 0x8074704274a074804280a087a0b470918271))).map Grid.toRows)
private def box28423_6_gram2_run0 : Option (Grid 12) := box28423_6_gram2_run0Rows.map Grid.ofRows
private theorem box28423_6_gram2_run0_eq : (box28423_6_gram1_left.bind (run row28423Orientation.signs 9 0x8074704274a074804280a087a0b470918271)) = box28423_6_gram2_run0 := by decide +kernel

private theorem box28423_6_gram2_run : box28423_6_gram1_left.bind (run row28423Orientation.signs 9 0x8074704274a074804280a087a0b470918271) = box28423_6_gram2_run0 :=
  box28423_6_gram2_run0_eq

def box28423_6_gram2 : Tree 12 := .close 9 0x8074704274a074804280a087a0b470918271
private theorem box28423_6_gram2_checked : box28423_6_gram2.checkToFrom row28423Orientation.signs (fun _ => false) box28423_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box28423_6_gram2_run (by decide +kernel)

private def box28423_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram1_right.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281827195215021829092804280328021809276a974a2b352b3b263649276327381928182718290748073804280328071802180b296927676927091978192818271))).map Grid.toRows)
private def box28423_6_gram3_run0 : Option (Grid 12) := box28423_6_gram3_run0Rows.map Grid.ofRows
private theorem box28423_6_gram3_run0_eq : (box28423_6_gram1_right.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281827195215021829092804280328021809276a974a2b352b3b263649276327381928182718290748073804280328071802180b296927676927091978192818271)) = box28423_6_gram3_run0 := by decide +kernel

private def box28423_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram3_run0.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281))).map Grid.toRows)
private def box28423_6_gram3_run32 : Option (Grid 12) := box28423_6_gram3_run32Rows.map Grid.ofRows
private theorem box28423_6_gram3_run32_eq : (box28423_6_gram3_run0.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281)) = box28423_6_gram3_run32 := by decide +kernel

private def box28423_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram3_run32.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140))).map Grid.toRows)
private def box28423_6_gram3_run64 : Option (Grid 12) := box28423_6_gram3_run64Rows.map Grid.ofRows
private theorem box28423_6_gram3_run64_eq : (box28423_6_gram3_run32.bind (run row28423Orientation.signs 32 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140)) = box28423_6_gram3_run64 := by decide +kernel

private def box28423_6_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram3_run64.bind (run row28423Orientation.signs 9 0x76a4a6b3ba5364a2a6926492764292815341))).map Grid.toRows)
private def box28423_6_gram3_run96 : Option (Grid 12) := box28423_6_gram3_run96Rows.map Grid.ofRows
private theorem box28423_6_gram3_run96_eq : (box28423_6_gram3_run64.bind (run row28423Orientation.signs 9 0x76a4a6b3ba5364a2a6926492764292815341)) = box28423_6_gram3_run96 := by decide +kernel

private theorem box28423_6_gram3_run : box28423_6_gram1_right.bind (run row28423Orientation.signs 105 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281827195215021829092804280328021809276a974a2b352b3b263649276327381928182718290748073804280328071802180b296927676927091978192818271) = box28423_6_gram3_run96 :=
  run_from_eq row28423Orientation.signs 32 73 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281827195215021829092804280328021809276a974a2b352b3b263649276327381928182718290748073804280328071802180b296927676927091978192818271 box28423_6_gram3_run0_eq (run_from_eq row28423Orientation.signs 32 41 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281 box28423_6_gram3_run32_eq (run_from_eq row28423Orientation.signs 32 9 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140 box28423_6_gram3_run64_eq (box28423_6_gram3_run96_eq)))

def box28423_6_gram3 : Tree 12 := .close 105 0x76a4a6b3ba5364a2a692649276429281534154b0b4a054a0748042802180a940b09882a7a697a287a0879276b984a2b364927062764270915091978192818271a84195b0b4a08290428032802180b940a140b498b098b2969276a0b4a194b9a36092a072764250919281827195b0b9a0b4a0829042802180a940b09860979276a0b4a2b3b9a36492b482a072764250919281827195215021829092804280328021809276a974a2b352b3b263649276327381928182718290748073804280328071802180b296927676927091978192818271
private theorem box28423_6_gram3_checked : box28423_6_gram3.checkToFrom row28423Orientation.signs (fun _ => false) box28423_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box28423_6_gram3_run (by decide +kernel)

def box28423_6_gram1 : Tree 12 := .split 8 0x5261a84165b365a3b098a6b3b9a3ba53 1 7 (-48858359049793) box28423_6_gram2 box28423_6_gram3
private theorem box28423_6_gram1_checked : box28423_6_gram1.checkToFrom row28423Orientation.signs (fun _ => false) box28423_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box28423_6_gram1_run box28423_6_gram1_left_eq box28423_6_gram1_right_eq box28423_6_gram2_checked box28423_6_gram3_checked

private def box28423_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_6_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53))).map Grid.toRows)
private def box28423_6_gram4_run0 : Option (Grid 12) := box28423_6_gram4_run0Rows.map Grid.ofRows
private theorem box28423_6_gram4_run0_eq : (box28423_6_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53)) = box28423_6_gram4_run0 := by decide +kernel

private theorem box28423_6_gram4_run : box28423_6_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53) = box28423_6_gram4_run0 :=
  box28423_6_gram4_run0_eq

def box28423_6_gram4 : Tree 12 := .close 2 0xa5b3ba53
private theorem box28423_6_gram4_checked : box28423_6_gram4.checkToFrom row28423Orientation.signs (fun _ => false) box28423_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box28423_6_gram4_run (by decide +kernel)

def box28423_6_gram0 : Tree 12 := .split 23 0x21809276a194a974b46361437692829071907480a69764974297927671846193b093b4838143a043904380437692 10 11 (148299555087141) box28423_6_gram1 box28423_6_gram4
private theorem box28423_6_gram0_checked : box28423_6_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_6_start = true :=
  Tree.checkToFrom_split_eq box28423_6_gram0_run box28423_6_gram0_left_eq box28423_6_gram0_right_eq box28423_6_gram1_checked box28423_6_gram4_checked

def box28423_6 : CoherenceTree 12 := .box box28423_6_gram0

theorem box28423_6_checked : box28423_6.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28423_6_gram0)
    box28423_6_start_eq box28423_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

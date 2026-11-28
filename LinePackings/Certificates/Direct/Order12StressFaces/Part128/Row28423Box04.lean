module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box28423_4_start : Option (Grid 12) := box28423_4_startRows.map Grid.ofRows
private theorem box28423_4_start_eq : (some (angleStart row28423Pattern row28423Cuts (208221114021707, 208590549928640))) = box28423_4_start := by decide +kernel

private def box28423_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_start.bind (run row28423Orientation.signs 23 0xb463829064979276a194a094b284a974769274804280b09842979276718464b3b093b483b9638143a04390438043))).map Grid.toRows)
private def box28423_4_gram0_run0 : Option (Grid 12) := box28423_4_gram0_run0Rows.map Grid.ofRows
private theorem box28423_4_gram0_run0_eq : (box28423_4_start.bind (run row28423Orientation.signs 23 0xb463829064979276a194a094b284a974769274804280b09842979276718464b3b093b483b9638143a04390438043)) = box28423_4_gram0_run0 := by decide +kernel

private theorem box28423_4_gram0_run : box28423_4_start.bind (run row28423Orientation.signs 23 0xb463829064979276a194a094b284a974769274804280b09842979276718464b3b093b483b9638143a04390438043) = box28423_4_gram0_run0 :=
  box28423_4_gram0_run0_eq

private def box28423_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_4_gram0_run0 0 0 10 11 (147429358930936) false).map Grid.toRows)
private def box28423_4_gram0_left : Option (Grid 12) := box28423_4_gram0_leftRows.map Grid.ofRows
private theorem box28423_4_gram0_left_eq : splitChild? row28423Orientation.signs box28423_4_gram0_run0 0 0 10 11 (147429358930936) false = box28423_4_gram0_left := by decide +kernel

private def box28423_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_4_gram0_run0 0 0 10 11 (147429358930936) true).map Grid.toRows)
private def box28423_4_gram0_right : Option (Grid 12) := box28423_4_gram0_rightRows.map Grid.ofRows
private theorem box28423_4_gram0_right_eq : splitChild? row28423Orientation.signs box28423_4_gram0_run0 0 0 10 11 (147429358930936) true = box28423_4_gram0_right := by decide +kernel

private def box28423_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram0_left.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b26376927091a8419280328082a771a4a194a974a2b3b2637480328082a77091a28082a7a08771a4a841a280a087a1b5a0b4a841a140b498b198b098a0b4b9a3ba53))).map Grid.toRows)
private def box28423_4_gram1_run0 : Option (Grid 12) := box28423_4_gram1_run0Rows.map Grid.ofRows
private theorem box28423_4_gram1_run0_eq : (box28423_4_gram0_left.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b26376927091a8419280328082a771a4a194a974a2b3b2637480328082a77091a28082a7a08771a4a841a280a087a1b5a0b4a841a140b498b198b098a0b4b9a3ba53)) = box28423_4_gram1_run0 := by decide +kernel

private def box28423_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram1_run0.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b263))).map Grid.toRows)
private def box28423_4_gram1_run32 : Option (Grid 12) := box28423_4_gram1_run32Rows.map Grid.ofRows
private theorem box28423_4_gram1_run32_eq : (box28423_4_gram1_run0.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b263)) = box28423_4_gram1_run32 := by decide +kernel

private def box28423_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram1_run32.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280))).map Grid.toRows)
private def box28423_4_gram1_run64 : Option (Grid 12) := box28423_4_gram1_run64Rows.map Grid.ofRows
private theorem box28423_4_gram1_run64_eq : (box28423_4_gram1_run32.bind (run row28423Orientation.signs 32 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280)) = box28423_4_gram1_run64 := by decide +kernel

private def box28423_4_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram1_run64.bind (run row28423Orientation.signs 25 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a8418290))).map Grid.toRows)
private def box28423_4_gram1_run96 : Option (Grid 12) := box28423_4_gram1_run96Rows.map Grid.ofRows
private theorem box28423_4_gram1_run96_eq : (box28423_4_gram1_run64.bind (run row28423Orientation.signs 25 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a8418290)) = box28423_4_gram1_run96 := by decide +kernel

private theorem box28423_4_gram1_run : box28423_4_gram0_left.bind (run row28423Orientation.signs 121 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b26376927091a8419280328082a771a4a194a974a2b3b2637480328082a77091a28082a7a08771a4a841a280a087a1b5a0b4a841a140b498b198b098a0b4b9a3ba53) = box28423_4_gram1_run96 :=
  run_from_eq row28423Orientation.signs 32 89 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b26376927091a8419280328082a771a4a194a974a2b3b2637480328082a77091a28082a7a08771a4a841a280a087a1b5a0b4a841a140b498b198b098a0b4b9a3ba53 box28423_4_gram1_run0_eq (run_from_eq row28423Orientation.signs 32 57 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b263 box28423_4_gram1_run32_eq (run_from_eq row28423Orientation.signs 32 25 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280 box28423_4_gram1_run64_eq (box28423_4_gram1_run96_eq)))

private def box28423_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_4_gram1_run96 0 0 2 5 (-122183691528736) false).map Grid.toRows)
private def box28423_4_gram1_left : Option (Grid 12) := box28423_4_gram1_leftRows.map Grid.ofRows
private theorem box28423_4_gram1_left_eq : splitChild? row28423Orientation.signs box28423_4_gram1_run96 0 0 2 5 (-122183691528736) false = box28423_4_gram1_left := by decide +kernel

private def box28423_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_4_gram1_run96 0 0 2 5 (-122183691528736) true).map Grid.toRows)
private def box28423_4_gram1_right : Option (Grid 12) := box28423_4_gram1_rightRows.map Grid.ofRows
private theorem box28423_4_gram1_right_eq : splitChild? row28423Orientation.signs box28423_4_gram1_run96 0 0 2 5 (-122183691528736) true = box28423_4_gram1_right := by decide +kernel

private def box28423_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram1_left.bind (run row28423Orientation.signs 8 0xa043a0727062a35260525341542152b0))).map Grid.toRows)
private def box28423_4_gram2_run0 : Option (Grid 12) := box28423_4_gram2_run0Rows.map Grid.ofRows
private theorem box28423_4_gram2_run0_eq : (box28423_4_gram1_left.bind (run row28423Orientation.signs 8 0xa043a0727062a35260525341542152b0)) = box28423_4_gram2_run0 := by decide +kernel

private theorem box28423_4_gram2_run : box28423_4_gram1_left.bind (run row28423Orientation.signs 8 0xa043a0727062a35260525341542152b0) = box28423_4_gram2_run0 :=
  box28423_4_gram2_run0_eq

def box28423_4_gram2 : Tree 12 := .close 8 0xa043a0727062a35260525341542152b0
private theorem box28423_4_gram2_checked : box28423_4_gram2.checkToFrom row28423Orientation.signs (fun _ => false) box28423_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box28423_4_gram2_run (by decide +kernel)

private def box28423_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram1_right.bind (run row28423Orientation.signs 20 0x42baa287b296a841b9a0b4a092804280a14082a7a087a0b4a194b482a8418290a1904280a940a140))).map Grid.toRows)
private def box28423_4_gram3_run0 : Option (Grid 12) := box28423_4_gram3_run0Rows.map Grid.ofRows
private theorem box28423_4_gram3_run0_eq : (box28423_4_gram1_right.bind (run row28423Orientation.signs 20 0x42baa287b296a841b9a0b4a092804280a14082a7a087a0b4a194b482a8418290a1904280a940a140)) = box28423_4_gram3_run0 := by decide +kernel

private theorem box28423_4_gram3_run : box28423_4_gram1_right.bind (run row28423Orientation.signs 20 0x42baa287b296a841b9a0b4a092804280a14082a7a087a0b4a194b482a8418290a1904280a940a140) = box28423_4_gram3_run0 :=
  box28423_4_gram3_run0_eq

def box28423_4_gram3 : Tree 12 := .close 20 0x42baa287b296a841b9a0b4a092804280a14082a7a087a0b4a194b482a8418290a1904280a940a140
private theorem box28423_4_gram3_checked : box28423_4_gram3.checkToFrom row28423Orientation.signs (fun _ => false) box28423_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box28423_4_gram3_run (by decide +kernel)

def box28423_4_gram1 : Tree 12 := .split 121 0x82a7a0879276a0b4a2b3b263b4827642a841748042803280a140b49882a7a087a0b4a194a2b3b9a3b263b4827082a841829042803280a940a14082a7a0879276a0b4a194a2b3b2637692b482a8418290928042803280a940a14082a79276a0b4a194a2b3b2637692b4828290928042803280a94082a7a0879276a0b4a2b3b2637692b482a841829092804280328082a79276a1b5a194a974a2b3b26376928290748092803280b19882a79276a2b3b9a3b26376927091a8419280328082a771a4a194a974a2b3b2637480328082a77091a28082a7a08771a4a841a280a087a1b5a0b4a841a140b498b198b098a0b4b9a3ba53 2 5 (-122183691528736) box28423_4_gram2 box28423_4_gram3
private theorem box28423_4_gram1_checked : box28423_4_gram1.checkToFrom row28423Orientation.signs (fun _ => false) box28423_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28423_4_gram1_run box28423_4_gram1_left_eq box28423_4_gram1_right_eq box28423_4_gram2_checked box28423_4_gram3_checked

private def box28423_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_4_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53))).map Grid.toRows)
private def box28423_4_gram4_run0 : Option (Grid 12) := box28423_4_gram4_run0Rows.map Grid.ofRows
private theorem box28423_4_gram4_run0_eq : (box28423_4_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53)) = box28423_4_gram4_run0 := by decide +kernel

private theorem box28423_4_gram4_run : box28423_4_gram0_right.bind (run row28423Orientation.signs 2 0xa5b3ba53) = box28423_4_gram4_run0 :=
  box28423_4_gram4_run0_eq

def box28423_4_gram4 : Tree 12 := .close 2 0xa5b3ba53
private theorem box28423_4_gram4_checked : box28423_4_gram4.checkToFrom row28423Orientation.signs (fun _ => false) box28423_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box28423_4_gram4_run (by decide +kernel)

def box28423_4_gram0 : Tree 12 := .split 23 0xb463829064979276a194a094b284a974769274804280b09842979276718464b3b093b483b9638143a04390438043 10 11 (147429358930936) box28423_4_gram1 box28423_4_gram4
private theorem box28423_4_gram0_checked : box28423_4_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_4_start = true :=
  Tree.checkToFrom_split_eq box28423_4_gram0_run box28423_4_gram0_left_eq box28423_4_gram0_right_eq box28423_4_gram1_checked box28423_4_gram4_checked

def box28423_4 : CoherenceTree 12 := .box box28423_4_gram0

theorem box28423_4_checked : box28423_4.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28423_4_gram0)
    box28423_4_start_eq box28423_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30657_2_start : Option (Grid 12) := box30657_2_startRows.map Grid.ofRows
private theorem box30657_2_start_eq : (some (angleStart row30657Pattern row30657Cuts (204526754952379, 204896190859312))) = box30657_2_start := by decide +kernel

private def box30657_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_start.bind (run row30657Orientation.signs 20 0x817471a4a4b782b784a7a28782bab3a973a9a4b8a4b784b7a2b782b742b753967586a685768597a3))).map Grid.toRows)
private def box30657_2_gram0_run0 : Option (Grid 12) := box30657_2_gram0_run0Rows.map Grid.ofRows
private theorem box30657_2_gram0_run0_eq : (box30657_2_start.bind (run row30657Orientation.signs 20 0x817471a4a4b782b784a7a28782bab3a973a9a4b8a4b784b7a2b782b742b753967586a685768597a3)) = box30657_2_gram0_run0 := by decide +kernel

private theorem box30657_2_gram0_run : box30657_2_start.bind (run row30657Orientation.signs 20 0x817471a4a4b782b784a7a28782bab3a973a9a4b8a4b784b7a2b782b742b753967586a685768597a3) = box30657_2_gram0_run0 :=
  box30657_2_gram0_run0_eq

private def box30657_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_2_gram0_run0 0 0 6 7 (81949969975120) false).map Grid.toRows)
private def box30657_2_gram0_left : Option (Grid 12) := box30657_2_gram0_leftRows.map Grid.ofRows
private theorem box30657_2_gram0_left_eq : splitChild? row30657Orientation.signs box30657_2_gram0_run0 0 0 6 7 (81949969975120) false = box30657_2_gram0_left := by decide +kernel

private def box30657_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_2_gram0_run0 0 0 6 7 (81949969975120) true).map Grid.toRows)
private def box30657_2_gram0_right : Option (Grid 12) := box30657_2_gram0_rightRows.map Grid.ofRows
private theorem box30657_2_gram0_right_eq : splitChild? row30657Orientation.signs box30657_2_gram0_run0 0 0 6 7 (81949969975120) true = box30657_2_gram0_right := by decide +kernel

private def box30657_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram0_left.bind (run row30657Orientation.signs 32 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b240b273b842b7b5a6b29653864386b376927692a3b073708275ba63b9a3b873b8a6b732b797b6b58654867386b37686b476b4b083807364b7a6877386b3766472))).map Grid.toRows)
private def box30657_2_gram1_run0 : Option (Grid 12) := box30657_2_gram1_run0Rows.map Grid.ofRows
private theorem box30657_2_gram1_run0_eq : (box30657_2_gram0_left.bind (run row30657Orientation.signs 32 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b240b273b842b7b5a6b29653864386b376927692a3b073708275ba63b9a3b873b8a6b732b797b6b58654867386b37686b476b4b083807364b7a6877386b3766472)) = box30657_2_gram1_run0 := by decide +kernel

private def box30657_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram1_run0.bind (run row30657Orientation.signs 20 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b2))).map Grid.toRows)
private def box30657_2_gram1_run32 : Option (Grid 12) := box30657_2_gram1_run32Rows.map Grid.ofRows
private theorem box30657_2_gram1_run32_eq : (box30657_2_gram1_run0.bind (run row30657Orientation.signs 20 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b2)) = box30657_2_gram1_run32 := by decide +kernel

private theorem box30657_2_gram1_run : box30657_2_gram0_left.bind (run row30657Orientation.signs 52 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b240b273b842b7b5a6b29653864386b376927692a3b073708275ba63b9a3b873b8a6b732b797b6b58654867386b37686b476b4b083807364b7a6877386b3766472) = box30657_2_gram1_run32 :=
  run_from_eq row30657Orientation.signs 32 20 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b240b273b842b7b5a6b29653864386b376927692a3b073708275ba63b9a3b873b8a6b732b797b6b58654867386b37686b476b4b083807364b7a6877386b3766472 box30657_2_gram1_run0_eq (box30657_2_gram1_run32_eq)

def box30657_2_gram1 : Tree 12 := .close 52 0xa93090a5a095a0656083a07380735073904370b240b2a07240515341504150b743a7a287b07370b240b273b842b7b5a6b29653864386b376927692a3b073708275ba63b9a3b873b8a6b732b797b6b58654867386b37686b476b4b083807364b7a6877386b3766472
private theorem box30657_2_gram1_checked : box30657_2_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box30657_2_gram1_run (by decide +kernel)

private theorem box30657_2_gram2_run : box30657_2_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_2_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_2_gram0_right

private def box30657_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_2_gram0_right 0 0 6 7 (115048190000737) false).map Grid.toRows)
private def box30657_2_gram2_left : Option (Grid 12) := box30657_2_gram2_leftRows.map Grid.ofRows
private theorem box30657_2_gram2_left_eq : splitChild? row30657Orientation.signs box30657_2_gram0_right 0 0 6 7 (115048190000737) false = box30657_2_gram2_left := by decide +kernel

private def box30657_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_2_gram0_right 0 0 6 7 (115048190000737) true).map Grid.toRows)
private def box30657_2_gram2_right : Option (Grid 12) := box30657_2_gram2_rightRows.map Grid.ofRows
private theorem box30657_2_gram2_right_eq : splitChild? row30657Orientation.signs box30657_2_gram0_right 0 0 6 7 (115048190000737) true = box30657_2_gram2_right := by decide +kernel

private def box30657_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram2_left.bind (run row30657Orientation.signs 32 0x763232a0a09590a39043a041504140b2a07270624051b07360735073b0727062607370625062b3763276607352a65486738653864386708275ba52a9a6b786b764b782b742b7649797b6b576b2769276))).map Grid.toRows)
private def box30657_2_gram3_run0 : Option (Grid 12) := box30657_2_gram3_run0Rows.map Grid.ofRows
private theorem box30657_2_gram3_run0_eq : (box30657_2_gram2_left.bind (run row30657Orientation.signs 32 0x763232a0a09590a39043a041504140b2a07270624051b07360735073b0727062607370625062b3763276607352a65486738653864386708275ba52a9a6b786b764b782b742b7649797b6b576b2769276)) = box30657_2_gram3_run0 := by decide +kernel

private def box30657_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram3_run0.bind (run row30657Orientation.signs 8 0x763232a0a09590a39043a041504140b2))).map Grid.toRows)
private def box30657_2_gram3_run32 : Option (Grid 12) := box30657_2_gram3_run32Rows.map Grid.ofRows
private theorem box30657_2_gram3_run32_eq : (box30657_2_gram3_run0.bind (run row30657Orientation.signs 8 0x763232a0a09590a39043a041504140b2)) = box30657_2_gram3_run32 := by decide +kernel

private theorem box30657_2_gram3_run : box30657_2_gram2_left.bind (run row30657Orientation.signs 40 0x763232a0a09590a39043a041504140b2a07270624051b07360735073b0727062607370625062b3763276607352a65486738653864386708275ba52a9a6b786b764b782b742b7649797b6b576b2769276) = box30657_2_gram3_run32 :=
  run_from_eq row30657Orientation.signs 32 8 0x763232a0a09590a39043a041504140b2a07270624051b07360735073b0727062607370625062b3763276607352a65486738653864386708275ba52a9a6b786b764b782b742b7649797b6b576b2769276 box30657_2_gram3_run0_eq (box30657_2_gram3_run32_eq)

def box30657_2_gram3 : Tree 12 := .close 40 0x763232a0a09590a39043a041504140b2a07270624051b07360735073b0727062607370625062b3763276607352a65486738653864386708275ba52a9a6b786b764b782b742b7649797b6b576b2769276
private theorem box30657_2_gram3_checked : box30657_2_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30657_2_gram3_run (by decide +kernel)

private def box30657_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram2_right.bind (run row30657Orientation.signs 32 0x321032a9a386318661a5817571b421b4b174a17471622130312063a932a96185b175317571b421b4a9b2532032a973b85287b3a692a6a386538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576))).map Grid.toRows)
private def box30657_2_gram4_run0 : Option (Grid 12) := box30657_2_gram4_run0Rows.map Grid.ofRows
private theorem box30657_2_gram4_run0_eq : (box30657_2_gram2_right.bind (run row30657Orientation.signs 32 0x321032a9a386318661a5817571b421b4b174a17471622130312063a932a96185b175317571b421b4a9b2532032a973b85287b3a692a6a386538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576)) = box30657_2_gram4_run0 := by decide +kernel

private def box30657_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_2_gram4_run0.bind (run row30657Orientation.signs 9 0x321032a9a386318661a5817571b421b4b174))).map Grid.toRows)
private def box30657_2_gram4_run32 : Option (Grid 12) := box30657_2_gram4_run32Rows.map Grid.ofRows
private theorem box30657_2_gram4_run32_eq : (box30657_2_gram4_run0.bind (run row30657Orientation.signs 9 0x321032a9a386318661a5817571b421b4b174)) = box30657_2_gram4_run32 := by decide +kernel

private theorem box30657_2_gram4_run : box30657_2_gram2_right.bind (run row30657Orientation.signs 41 0x321032a9a386318661a5817571b421b4b174a17471622130312063a932a96185b175317571b421b4a9b2532032a973b85287b3a692a6a386538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576) = box30657_2_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 9 0x321032a9a386318661a5817571b421b4b174a17471622130312063a932a96185b175317571b421b4a9b2532032a973b85287b3a692a6a386538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576 box30657_2_gram4_run0_eq (box30657_2_gram4_run32_eq)

def box30657_2_gram4 : Tree 12 := .close 41 0x321032a9a386318661a5817571b421b4b174a17471622130312063a932a96185b175317571b421b4a9b2532032a973b85287b3a692a6a386538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576
private theorem box30657_2_gram4_checked : box30657_2_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30657_2_gram4_run (by decide +kernel)

def box30657_2_gram2 : Tree 12 := .split 0 0x0 6 7 (115048190000737) box30657_2_gram3 box30657_2_gram4
private theorem box30657_2_gram2_checked : box30657_2_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_2_gram2_run box30657_2_gram2_left_eq box30657_2_gram2_right_eq box30657_2_gram3_checked box30657_2_gram4_checked

def box30657_2_gram0 : Tree 12 := .split 20 0x817471a4a4b782b784a7a28782bab3a973a9a4b8a4b784b7a2b782b742b753967586a685768597a3 6 7 (81949969975120) box30657_2_gram1 box30657_2_gram2
private theorem box30657_2_gram0_checked : box30657_2_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_2_start = true :=
  Tree.checkToFrom_split_eq box30657_2_gram0_run box30657_2_gram0_left_eq box30657_2_gram0_right_eq box30657_2_gram1_checked box30657_2_gram2_checked

def box30657_2 : CoherenceTree 12 := .box box30657_2_gram0

theorem box30657_2_checked : box30657_2.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30657_2_gram0)
    box30657_2_start_eq box30657_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

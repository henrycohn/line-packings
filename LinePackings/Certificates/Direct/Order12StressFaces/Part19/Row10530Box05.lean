module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10530_5_start : Option (Grid 12) := box10530_5_startRows.map Grid.ofRows
private theorem box10530_5_start_eq : (some (angleStart row10530Pattern row10530Cuts (207482242207841, 207851678114774))) = box10530_5_start := by decide +kernel

private def box10530_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_start.bind (run row10530Orientation.signs 1 0x98a6))).map Grid.toRows)
private def box10530_5_gram0_run0 : Option (Grid 12) := box10530_5_gram0_run0Rows.map Grid.ofRows
private theorem box10530_5_gram0_run0_eq : (box10530_5_start.bind (run row10530Orientation.signs 1 0x98a6)) = box10530_5_gram0_run0 := by decide +kernel

private theorem box10530_5_gram0_run : box10530_5_start.bind (run row10530Orientation.signs 1 0x98a6) = box10530_5_gram0_run0 :=
  box10530_5_gram0_run0_eq

private def box10530_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_5_gram0_run0 0 0 3 9 (-116128698489512) false).map Grid.toRows)
private def box10530_5_gram0_left : Option (Grid 12) := box10530_5_gram0_leftRows.map Grid.ofRows
private theorem box10530_5_gram0_left_eq : splitChild? row10530Orientation.signs box10530_5_gram0_run0 0 0 3 9 (-116128698489512) false = box10530_5_gram0_left := by decide +kernel

private def box10530_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_5_gram0_run0 0 0 3 9 (-116128698489512) true).map Grid.toRows)
private def box10530_5_gram0_right : Option (Grid 12) := box10530_5_gram0_rightRows.map Grid.ofRows
private theorem box10530_5_gram0_right_eq : splitChild? row10530Orientation.signs box10530_5_gram0_run0 0 0 3 9 (-116128698489512) true = box10530_5_gram0_right := by decide +kernel

private def box10530_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_5_gram1_run0 : Option (Grid 12) := box10530_5_gram1_run0Rows.map Grid.ofRows
private theorem box10530_5_gram1_run0_eq : (box10530_5_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_5_gram1_run0 := by decide +kernel

private theorem box10530_5_gram1_run : box10530_5_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_5_gram1_run0 :=
  box10530_5_gram1_run0_eq

def box10530_5_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_5_gram1_checked : box10530_5_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_5_gram1_run (by decide +kernel)

private def box10530_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram0_right.bind (run row10530Orientation.signs 15 0x403143804310403143804310403143804310403143104031438076934031))).map Grid.toRows)
private def box10530_5_gram2_run0 : Option (Grid 12) := box10530_5_gram2_run0Rows.map Grid.ofRows
private theorem box10530_5_gram2_run0_eq : (box10530_5_gram0_right.bind (run row10530Orientation.signs 15 0x403143804310403143804310403143804310403143104031438076934031)) = box10530_5_gram2_run0 := by decide +kernel

private theorem box10530_5_gram2_run : box10530_5_gram0_right.bind (run row10530Orientation.signs 15 0x403143804310403143804310403143804310403143104031438076934031) = box10530_5_gram2_run0 :=
  box10530_5_gram2_run0_eq

private def box10530_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_5_gram2_run0 0 0 3 4 (96372400788563) false).map Grid.toRows)
private def box10530_5_gram2_left : Option (Grid 12) := box10530_5_gram2_leftRows.map Grid.ofRows
private theorem box10530_5_gram2_left_eq : splitChild? row10530Orientation.signs box10530_5_gram2_run0 0 0 3 4 (96372400788563) false = box10530_5_gram2_left := by decide +kernel

private def box10530_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_5_gram2_run0 0 0 3 4 (96372400788563) true).map Grid.toRows)
private def box10530_5_gram2_right : Option (Grid 12) := box10530_5_gram2_rightRows.map Grid.ofRows
private theorem box10530_5_gram2_right_eq : splitChild? row10530Orientation.signs box10530_5_gram2_run0 0 0 3 4 (96372400788563) true = box10530_5_gram2_right := by decide +kernel

private def box10530_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram2_left.bind (run row10530Orientation.signs 32 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063b643704360327691403143803260b37670b46184608464b3b6438143b043603240314380326076b8b37664b3b673b073b643874140314380b384b37481434031))).map Grid.toRows)
private def box10530_5_gram3_run0 : Option (Grid 12) := box10530_5_gram3_run0Rows.map Grid.ofRows
private theorem box10530_5_gram3_run0_eq : (box10530_5_gram2_left.bind (run row10530Orientation.signs 32 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063b643704360327691403143803260b37670b46184608464b3b6438143b043603240314380326076b8b37664b3b673b073b643874140314380b384b37481434031)) = box10530_5_gram3_run0 := by decide +kernel

private def box10530_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram3_run0.bind (run row10530Orientation.signs 32 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063))).map Grid.toRows)
private def box10530_5_gram3_run32 : Option (Grid 12) := box10530_5_gram3_run32Rows.map Grid.ofRows
private theorem box10530_5_gram3_run32_eq : (box10530_5_gram3_run0.bind (run row10530Orientation.signs 32 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063)) = box10530_5_gram3_run32 := by decide +kernel

private def box10530_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram3_run32.bind (run row10530Orientation.signs 10 0x3041437640766374607460737463764376914380))).map Grid.toRows)
private def box10530_5_gram3_run64 : Option (Grid 12) := box10530_5_gram3_run64Rows.map Grid.ofRows
private theorem box10530_5_gram3_run64_eq : (box10530_5_gram3_run32.bind (run row10530Orientation.signs 10 0x3041437640766374607460737463764376914380)) = box10530_5_gram3_run64 := by decide +kernel

private theorem box10530_5_gram3_run : box10530_5_gram2_left.bind (run row10530Orientation.signs 74 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063b643704360327691403143803260b37670b46184608464b3b6438143b043603240314380326076b8b37664b3b673b073b643874140314380b384b37481434031) = box10530_5_gram3_run64 :=
  run_from_eq row10530Orientation.signs 32 42 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063b643704360327691403143803260b37670b46184608464b3b6438143b043603240314380326076b8b37664b3b673b073b643874140314380b384b37481434031 box10530_5_gram3_run0_eq (run_from_eq row10530Orientation.signs 32 10 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063 box10530_5_gram3_run32_eq (box10530_5_gram3_run64_eq))

def box10530_5_gram3 : Tree 12 := .close 74 0x30414376407663746074607374637643769143806470617063b8b3766174607460737063b64376437043769140316470617063b8b37661846074b6737063b6437643603276914380647061703260b37660747063b643704360327691403143803260b37670b46184608464b3b6438143b043603240314380326076b8b37664b3b673b073b643874140314380b384b37481434031
private theorem box10530_5_gram3_checked : box10530_5_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box10530_5_gram3_run (by decide +kernel)

private def box10530_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram2_right.bind (run row10530Orientation.signs 32 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a0414031647061703260431076b8a19861846084987471838743b643814380437043603240316470326087404310b0737043604360324031326043106084b374649340314310))).map Grid.toRows)
private def box10530_5_gram4_run0 : Option (Grid 12) := box10530_5_gram4_run0Rows.map Grid.ofRows
private theorem box10530_5_gram4_run0_eq : (box10530_5_gram2_right.bind (run row10530Orientation.signs 32 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a0414031647061703260431076b8a19861846084987471838743b643814380437043603240316470326087404310b0737043604360324031326043106084b374649340314310)) = box10530_5_gram4_run0 := by decide +kernel

private def box10530_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram4_run0.bind (run row10530Orientation.signs 32 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a04140316470))).map Grid.toRows)
private def box10530_5_gram4_run32 : Option (Grid 12) := box10530_5_gram4_run32Rows.map Grid.ofRows
private theorem box10530_5_gram4_run32_eq : (box10530_5_gram4_run0.bind (run row10530Orientation.signs 32 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a04140316470)) = box10530_5_gram4_run32 := by decide +kernel

private def box10530_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_5_gram4_run32.bind (run row10530Orientation.signs 4 0xb2a5b274a2637263))).map Grid.toRows)
private def box10530_5_gram4_run64 : Option (Grid 12) := box10530_5_gram4_run64Rows.map Grid.ofRows
private theorem box10530_5_gram4_run64_eq : (box10530_5_gram4_run32.bind (run row10530Orientation.signs 4 0xb2a5b274a2637263)) = box10530_5_gram4_run64 := by decide +kernel

private theorem box10530_5_gram4_run : box10530_5_gram2_right.bind (run row10530Orientation.signs 68 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a0414031647061703260431076b8a19861846084987471838743b643814380437043603240316470326087404310b0737043604360324031326043106084b374649340314310) = box10530_5_gram4_run64 :=
  run_from_eq row10530Orientation.signs 32 36 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a0414031647061703260431076b8a19861846084987471838743b643814380437043603240316470326087404310b0737043604360324031326043106084b374649340314310 box10530_5_gram4_run0_eq (run_from_eq row10530Orientation.signs 32 4 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a04140316470 box10530_5_gram4_run32_eq (box10530_5_gram4_run64_eq))

def box10530_5_gram4 : Tree 12 := .close 68 0xb2a5b274a263726342637643a341423174603260ba407640a3402130632043104296a076a094b0849084b0746074647390739263804370436032769198719371a741a0414031647061703260431076b8a19861846084987471838743b643814380437043603240316470326087404310b0737043604360324031326043106084b374649340314310
private theorem box10530_5_gram4_checked : box10530_5_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_5_gram4_run (by decide +kernel)

def box10530_5_gram2 : Tree 12 := .split 15 0x403143804310403143804310403143804310403143104031438076934031 3 4 (96372400788563) box10530_5_gram3 box10530_5_gram4
private theorem box10530_5_gram2_checked : box10530_5_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_5_gram2_run box10530_5_gram2_left_eq box10530_5_gram2_right_eq box10530_5_gram3_checked box10530_5_gram4_checked

def box10530_5_gram0 : Tree 12 := .split 1 0x98a6 3 9 (-116128698489512) box10530_5_gram1 box10530_5_gram2
private theorem box10530_5_gram0_checked : box10530_5_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_5_start = true :=
  Tree.checkToFrom_split_eq box10530_5_gram0_run box10530_5_gram0_left_eq box10530_5_gram0_right_eq box10530_5_gram1_checked box10530_5_gram2_checked

def box10530_5 : CoherenceTree 12 := .box box10530_5_gram0

theorem box10530_5_checked : box10530_5.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10530_5_gram0)
    box10530_5_start_eq box10530_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

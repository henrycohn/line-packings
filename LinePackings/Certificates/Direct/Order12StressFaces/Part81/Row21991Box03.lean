module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21991_3_start : Option (Grid 12) := box21991_3_startRows.map Grid.ofRows
private theorem box21991_3_start_eq : (some (angleStart row21991Pattern row21991Cuts (205265626766245, 205635062673177))) = box21991_3_start := by decide +kernel

private def box21991_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_start.bind (run row21991Orientation.signs 32 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8b37521532130321073b8215321303210b375b0832153805150212130321073b8b4a5b37521532130321097baa5b785b7a5877385215354813251946021303210))).map Grid.toRows)
private def box21991_3_gram0_run0 : Option (Grid 12) := box21991_3_gram0_run0Rows.map Grid.ofRows
private theorem box21991_3_gram0_run0_eq : (box21991_3_start.bind (run row21991Orientation.signs 32 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8b37521532130321073b8215321303210b375b0832153805150212130321073b8b4a5b37521532130321097baa5b785b7a5877385215354813251946021303210)) = box21991_3_gram0_run0 := by decide +kernel

private def box21991_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram0_run0.bind (run row21991Orientation.signs 32 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8))).map Grid.toRows)
private def box21991_3_gram0_run32 : Option (Grid 12) := box21991_3_gram0_run32Rows.map Grid.ofRows
private theorem box21991_3_gram0_run32_eq : (box21991_3_gram0_run0.bind (run row21991Orientation.signs 32 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8)) = box21991_3_gram0_run32 := by decide +kernel

private def box21991_3_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram0_run32.bind (run row21991Orientation.signs 21 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273))).map Grid.toRows)
private def box21991_3_gram0_run64 : Option (Grid 12) := box21991_3_gram0_run64Rows.map Grid.ofRows
private theorem box21991_3_gram0_run64_eq : (box21991_3_gram0_run32.bind (run row21991Orientation.signs 21 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273)) = box21991_3_gram0_run64 := by decide +kernel

private theorem box21991_3_gram0_run : box21991_3_start.bind (run row21991Orientation.signs 85 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8b37521532130321073b8215321303210b375b0832153805150212130321073b8b4a5b37521532130321097baa5b785b7a5877385215354813251946021303210) = box21991_3_gram0_run64 :=
  run_from_eq row21991Orientation.signs 32 53 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8b37521532130321073b8215321303210b375b0832153805150212130321073b8b4a5b37521532130321097baa5b785b7a5877385215354813251946021303210 box21991_3_gram0_run0_eq (run_from_eq row21991Orientation.signs 32 21 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8 box21991_3_gram0_run32_eq (box21991_3_gram0_run64_eq))

private def box21991_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram0_run64 0 0 0 7 (132752817088043) false).map Grid.toRows)
private def box21991_3_gram0_left : Option (Grid 12) := box21991_3_gram0_leftRows.map Grid.ofRows
private theorem box21991_3_gram0_left_eq : splitChild? row21991Orientation.signs box21991_3_gram0_run64 0 0 0 7 (132752817088043) false = box21991_3_gram0_left := by decide +kernel

private def box21991_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram0_run64 0 0 0 7 (132752817088043) true).map Grid.toRows)
private def box21991_3_gram0_right : Option (Grid 12) := box21991_3_gram0_rightRows.map Grid.ofRows
private theorem box21991_3_gram0_right_eq : splitChild? row21991Orientation.signs box21991_3_gram0_run64 0 0 0 7 (132752817088043) true = box21991_3_gram0_right := by decide +kernel

private def box21991_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram0_left.bind (run row21991Orientation.signs 32 0x90a49083a04343a2a072807280514231403194a0984021304310321085b740b7b4a782a74385b07570b490a4b084b054a2735073215343a2a0728072753254814281827174907130))).map Grid.toRows)
private def box21991_3_gram1_run0 : Option (Grid 12) := box21991_3_gram1_run0Rows.map Grid.ofRows
private theorem box21991_3_gram1_run0_eq : (box21991_3_gram0_left.bind (run row21991Orientation.signs 32 0x90a49083a04343a2a072807280514231403194a0984021304310321085b740b7b4a782a74385b07570b490a4b084b054a2735073215343a2a0728072753254814281827174907130)) = box21991_3_gram1_run0 := by decide +kernel

private def box21991_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram1_run0.bind (run row21991Orientation.signs 4 0x90a49083a04343a2))).map Grid.toRows)
private def box21991_3_gram1_run32 : Option (Grid 12) := box21991_3_gram1_run32Rows.map Grid.ofRows
private theorem box21991_3_gram1_run32_eq : (box21991_3_gram1_run0.bind (run row21991Orientation.signs 4 0x90a49083a04343a2)) = box21991_3_gram1_run32 := by decide +kernel

private theorem box21991_3_gram1_run : box21991_3_gram0_left.bind (run row21991Orientation.signs 36 0x90a49083a04343a2a072807280514231403194a0984021304310321085b740b7b4a782a74385b07570b490a4b084b054a2735073215343a2a0728072753254814281827174907130) = box21991_3_gram1_run32 :=
  run_from_eq row21991Orientation.signs 32 4 0x90a49083a04343a2a072807280514231403194a0984021304310321085b740b7b4a782a74385b07570b490a4b084b054a2735073215343a2a0728072753254814281827174907130 box21991_3_gram1_run0_eq (box21991_3_gram1_run32_eq)

def box21991_3_gram1 : Tree 12 := .close 36 0x90a49083a04343a2a072807280514231403194a0984021304310321085b740b7b4a782a74385b07570b490a4b084b054a2735073215343a2a0728072753254814281827174907130
private theorem box21991_3_gram1_checked : box21991_3_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21991_3_gram1_run (by decide +kernel)

private theorem box21991_3_gram2_run : box21991_3_gram0_right.bind (run row21991Orientation.signs 0 0x0) = box21991_3_gram0_right :=
  run_from_zero row21991Orientation.signs 0 box21991_3_gram0_right

private def box21991_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram0_right 0 0 0 8 (153730974873032) false).map Grid.toRows)
private def box21991_3_gram2_left : Option (Grid 12) := box21991_3_gram2_leftRows.map Grid.ofRows
private theorem box21991_3_gram2_left_eq : splitChild? row21991Orientation.signs box21991_3_gram0_right 0 0 0 8 (153730974873032) false = box21991_3_gram2_left := by decide +kernel

private def box21991_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram0_right 0 0 0 8 (153730974873032) true).map Grid.toRows)
private def box21991_3_gram2_right : Option (Grid 12) := box21991_3_gram2_rightRows.map Grid.ofRows
private theorem box21991_3_gram2_right_eq : splitChild? row21991Orientation.signs box21991_3_gram0_right 0 0 0 8 (153730974873032) true = box21991_3_gram2_right := by decide +kernel

private def box21991_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram2_left.bind (run row21991Orientation.signs 5 0x90a49460a08790839840))).map Grid.toRows)
private def box21991_3_gram3_run0 : Option (Grid 12) := box21991_3_gram3_run0Rows.map Grid.ofRows
private theorem box21991_3_gram3_run0_eq : (box21991_3_gram2_left.bind (run row21991Orientation.signs 5 0x90a49460a08790839840)) = box21991_3_gram3_run0 := by decide +kernel

private theorem box21991_3_gram3_run : box21991_3_gram2_left.bind (run row21991Orientation.signs 5 0x90a49460a08790839840) = box21991_3_gram3_run0 :=
  box21991_3_gram3_run0_eq

def box21991_3_gram3 : Tree 12 := .close 5 0x90a49460a08790839840
private theorem box21991_3_gram3_checked : box21991_3_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21991_3_gram3_run (by decide +kernel)

private def box21991_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram2_right.bind (run row21991Orientation.signs 5 0x76a4a690a087a094a084))).map Grid.toRows)
private def box21991_3_gram4_run0 : Option (Grid 12) := box21991_3_gram4_run0Rows.map Grid.ofRows
private theorem box21991_3_gram4_run0_eq : (box21991_3_gram2_right.bind (run row21991Orientation.signs 5 0x76a4a690a087a094a084)) = box21991_3_gram4_run0 := by decide +kernel

private theorem box21991_3_gram4_run : box21991_3_gram2_right.bind (run row21991Orientation.signs 5 0x76a4a690a087a094a084) = box21991_3_gram4_run0 :=
  box21991_3_gram4_run0_eq

private def box21991_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram4_run0 0 0 0 7 (169193939880610) false).map Grid.toRows)
private def box21991_3_gram4_left : Option (Grid 12) := box21991_3_gram4_leftRows.map Grid.ofRows
private theorem box21991_3_gram4_left_eq : splitChild? row21991Orientation.signs box21991_3_gram4_run0 0 0 0 7 (169193939880610) false = box21991_3_gram4_left := by decide +kernel

private def box21991_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_3_gram4_run0 0 0 0 7 (169193939880610) true).map Grid.toRows)
private def box21991_3_gram4_right : Option (Grid 12) := box21991_3_gram4_rightRows.map Grid.ofRows
private theorem box21991_3_gram4_right_eq : splitChild? row21991Orientation.signs box21991_3_gram4_run0 0 0 0 7 (169193939880610) true = box21991_3_gram4_right := by decide +kernel

private def box21991_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram4_left.bind (run row21991Orientation.signs 11 0xa930a0b790b7b0a7b097b087a06490a3a07260729762))).map Grid.toRows)
private def box21991_3_gram5_run0 : Option (Grid 12) := box21991_3_gram5_run0Rows.map Grid.ofRows
private theorem box21991_3_gram5_run0_eq : (box21991_3_gram4_left.bind (run row21991Orientation.signs 11 0xa930a0b790b7b0a7b097b087a06490a3a07260729762)) = box21991_3_gram5_run0 := by decide +kernel

private theorem box21991_3_gram5_run : box21991_3_gram4_left.bind (run row21991Orientation.signs 11 0xa930a0b790b7b0a7b097b087a06490a3a07260729762) = box21991_3_gram5_run0 :=
  box21991_3_gram5_run0_eq

def box21991_3_gram5 : Tree 12 := .close 11 0xa930a0b790b7b0a7b097b087a06490a3a07260729762
private theorem box21991_3_gram5_checked : box21991_3_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21991_3_gram5_run (by decide +kernel)

private def box21991_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram4_right.bind (run row21991Orientation.signs 32 0xb761762121307120321071b6b17561a421a47532a13232a0b690a69071302130a3b873b8b3874296b375a09492a390a3b083a27321537532428194a032a0a3b873b8b387a087b3757320))).map Grid.toRows)
private def box21991_3_gram6_run0 : Option (Grid 12) := box21991_3_gram6_run0Rows.map Grid.ofRows
private theorem box21991_3_gram6_run0_eq : (box21991_3_gram4_right.bind (run row21991Orientation.signs 32 0xb761762121307120321071b6b17561a421a47532a13232a0b690a69071302130a3b873b8b3874296b375a09492a390a3b083a27321537532428194a032a0a3b873b8b387a087b3757320)) = box21991_3_gram6_run0 := by decide +kernel

private def box21991_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_3_gram6_run0.bind (run row21991Orientation.signs 5 0xb7617621213071203210))).map Grid.toRows)
private def box21991_3_gram6_run32 : Option (Grid 12) := box21991_3_gram6_run32Rows.map Grid.ofRows
private theorem box21991_3_gram6_run32_eq : (box21991_3_gram6_run0.bind (run row21991Orientation.signs 5 0xb7617621213071203210)) = box21991_3_gram6_run32 := by decide +kernel

private theorem box21991_3_gram6_run : box21991_3_gram4_right.bind (run row21991Orientation.signs 37 0xb761762121307120321071b6b17561a421a47532a13232a0b690a69071302130a3b873b8b3874296b375a09492a390a3b083a27321537532428194a032a0a3b873b8b387a087b3757320) = box21991_3_gram6_run32 :=
  run_from_eq row21991Orientation.signs 32 5 0xb761762121307120321071b6b17561a421a47532a13232a0b690a69071302130a3b873b8b3874296b375a09492a390a3b083a27321537532428194a032a0a3b873b8b387a087b3757320 box21991_3_gram6_run0_eq (box21991_3_gram6_run32_eq)

def box21991_3_gram6 : Tree 12 := .close 37 0xb761762121307120321071b6b17561a421a47532a13232a0b690a69071302130a3b873b8b3874296b375a09492a390a3b083a27321537532428194a032a0a3b873b8b387a087b3757320
private theorem box21991_3_gram6_checked : box21991_3_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box21991_3_gram6_run (by decide +kernel)

def box21991_3_gram4 : Tree 12 := .split 5 0x76a4a690a087a094a084 0 7 (169193939880610) box21991_3_gram5 box21991_3_gram6
private theorem box21991_3_gram4_checked : box21991_3_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box21991_3_gram4_run box21991_3_gram4_left_eq box21991_3_gram4_right_eq box21991_3_gram5_checked box21991_3_gram6_checked

def box21991_3_gram2 : Tree 12 := .split 0 0x0 0 8 (153730974873032) box21991_3_gram3 box21991_3_gram4
private theorem box21991_3_gram2_checked : box21991_3_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_3_gram2_run box21991_3_gram2_left_eq box21991_3_gram2_right_eq box21991_3_gram3_checked box21991_3_gram4_checked

def box21991_3_gram0 : Tree 12 := .split 85 0x73b885b7b4a782a742967485b37570b4b084b05497a3a273976275325481321073b885b7b37592a3a273215376a27532a690321073b8b4a77485b375a084a273a072753280512130321073b885b7b375a273215375322130321073b8b3752153753254812130321073b8b37521532130321073b8215321303210b375b0832153805150212130321073b8b4a5b37521532130321097baa5b785b7a5877385215354813251946021303210 0 7 (132752817088043) box21991_3_gram1 box21991_3_gram2
private theorem box21991_3_gram0_checked : box21991_3_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_3_start = true :=
  Tree.checkToFrom_split_eq box21991_3_gram0_run box21991_3_gram0_left_eq box21991_3_gram0_right_eq box21991_3_gram1_checked box21991_3_gram2_checked

def box21991_3 : CoherenceTree 12 := .box box21991_3_gram0

theorem box21991_3_checked : box21991_3.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21991_3_gram0)
    box21991_3_start_eq box21991_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

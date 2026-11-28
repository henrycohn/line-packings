module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21991_2_start : Option (Grid 12) := box21991_2_startRows.map Grid.ofRows
private theorem box21991_2_start_eq : (some (angleStart row21991Pattern row21991Cuts (204896190859312, 205265626766245))) = box21991_2_start := by decide +kernel

private def box21991_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_start.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8b375215375322130321073b8b375b083a27321532130321073b8b4a5b375a08421535481805150212130321097baa5b785b7a587738521533251946021303210))).map Grid.toRows)
private def box21991_2_gram0_run0 : Option (Grid 12) := box21991_2_gram0_run0Rows.map Grid.ofRows
private theorem box21991_2_gram0_run0_eq : (box21991_2_start.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8b375215375322130321073b8b375b083a27321532130321073b8b4a5b375a08421535481805150212130321097baa5b785b7a587738521533251946021303210)) = box21991_2_gram0_run0 := by decide +kernel

private def box21991_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram0_run0.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8))).map Grid.toRows)
private def box21991_2_gram0_run32 : Option (Grid 12) := box21991_2_gram0_run32Rows.map Grid.ofRows
private theorem box21991_2_gram0_run32_eq : (box21991_2_gram0_run0.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8)) = box21991_2_gram0_run32 := by decide +kernel

private def box21991_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram0_run32.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b3757532548121303210))).map Grid.toRows)
private def box21991_2_gram0_run64 : Option (Grid 12) := box21991_2_gram0_run64Rows.map Grid.ofRows
private theorem box21991_2_gram0_run64_eq : (box21991_2_gram0_run32.bind (run row21991Orientation.signs 32 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b3757532548121303210)) = box21991_2_gram0_run64 := by decide +kernel

private def box21991_2_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram0_run64.bind (run row21991Orientation.signs 8 0x85b754b7b4a774b576a2976275325481))).map Grid.toRows)
private def box21991_2_gram0_run96 : Option (Grid 12) := box21991_2_gram0_run96Rows.map Grid.ofRows
private theorem box21991_2_gram0_run96_eq : (box21991_2_gram0_run64.bind (run row21991Orientation.signs 8 0x85b754b7b4a774b576a2976275325481)) = box21991_2_gram0_run96 := by decide +kernel

private theorem box21991_2_gram0_run : box21991_2_start.bind (run row21991Orientation.signs 104 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8b375215375322130321073b8b375b083a27321532130321073b8b4a5b375a08421535481805150212130321097baa5b785b7a587738521533251946021303210) = box21991_2_gram0_run96 :=
  run_from_eq row21991Orientation.signs 32 72 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8b375215375322130321073b8b375b083a27321532130321073b8b4a5b375a08421535481805150212130321097baa5b785b7a587738521533251946021303210 box21991_2_gram0_run0_eq (run_from_eq row21991Orientation.signs 32 40 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8 box21991_2_gram0_run32_eq (run_from_eq row21991Orientation.signs 32 8 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b3757532548121303210 box21991_2_gram0_run64_eq (box21991_2_gram0_run96_eq)))

private def box21991_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_2_gram0_run96 0 0 0 7 (142993500830511) false).map Grid.toRows)
private def box21991_2_gram0_left : Option (Grid 12) := box21991_2_gram0_leftRows.map Grid.ofRows
private theorem box21991_2_gram0_left_eq : splitChild? row21991Orientation.signs box21991_2_gram0_run96 0 0 0 7 (142993500830511) false = box21991_2_gram0_left := by decide +kernel

private def box21991_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_2_gram0_run96 0 0 0 7 (142993500830511) true).map Grid.toRows)
private def box21991_2_gram0_right : Option (Grid 12) := box21991_2_gram0_rightRows.map Grid.ofRows
private theorem box21991_2_gram0_right_eq : splitChild? row21991Orientation.signs box21991_2_gram0_run96 0 0 0 7 (142993500830511) true = box21991_2_gram0_right := by decide +kernel

private def box21991_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram0_left.bind (run row21991Orientation.signs 18 0x40a994b7a0b740b7b4a7b097b07570b490a4a084b05497a35073a0729762805174b07690))).map Grid.toRows)
private def box21991_2_gram1_run0 : Option (Grid 12) := box21991_2_gram1_run0Rows.map Grid.ofRows
private theorem box21991_2_gram1_run0_eq : (box21991_2_gram0_left.bind (run row21991Orientation.signs 18 0x40a994b7a0b740b7b4a7b097b07570b490a4a084b05497a35073a0729762805174b07690)) = box21991_2_gram1_run0 := by decide +kernel

private theorem box21991_2_gram1_run : box21991_2_gram0_left.bind (run row21991Orientation.signs 18 0x40a994b7a0b740b7b4a7b097b07570b490a4a084b05497a35073a0729762805174b07690) = box21991_2_gram1_run0 :=
  box21991_2_gram1_run0_eq

def box21991_2_gram1 : Tree 12 := .close 18 0x40a994b7a0b740b7b4a7b097b07570b490a4a084b05497a35073a0729762805174b07690
private theorem box21991_2_gram1_checked : box21991_2_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21991_2_gram1_run (by decide +kernel)

private def box21991_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram0_right.bind (run row21991Orientation.signs 32 0x54b7b4a780a774b59485a0949583b4a774b59485985498b7a5b795b754b7b4a774b597a39762753276a2a690321073b854b7b4a774b5a094a0b7b4a7a08774b5b375b05492a3a27321535481))).map Grid.toRows)
private def box21991_2_gram2_run0 : Option (Grid 12) := box21991_2_gram2_run0Rows.map Grid.ofRows
private theorem box21991_2_gram2_run0_eq : (box21991_2_gram0_right.bind (run row21991Orientation.signs 32 0x54b7b4a780a774b59485a0949583b4a774b59485985498b7a5b795b754b7b4a774b597a39762753276a2a690321073b854b7b4a774b5a094a0b7b4a7a08774b5b375b05492a3a27321535481)) = box21991_2_gram2_run0 := by decide +kernel

private def box21991_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram2_run0.bind (run row21991Orientation.signs 6 0x54b7b4a780a774b59485a094))).map Grid.toRows)
private def box21991_2_gram2_run32 : Option (Grid 12) := box21991_2_gram2_run32Rows.map Grid.ofRows
private theorem box21991_2_gram2_run32_eq : (box21991_2_gram2_run0.bind (run row21991Orientation.signs 6 0x54b7b4a780a774b59485a094)) = box21991_2_gram2_run32 := by decide +kernel

private theorem box21991_2_gram2_run : box21991_2_gram0_right.bind (run row21991Orientation.signs 38 0x54b7b4a780a774b59485a0949583b4a774b59485985498b7a5b795b754b7b4a774b597a39762753276a2a690321073b854b7b4a774b5a094a0b7b4a7a08774b5b375b05492a3a27321535481) = box21991_2_gram2_run32 :=
  run_from_eq row21991Orientation.signs 32 6 0x54b7b4a780a774b59485a0949583b4a774b59485985498b7a5b795b754b7b4a774b597a39762753276a2a690321073b854b7b4a774b5a094a0b7b4a7a08774b5b375b05492a3a27321535481 box21991_2_gram2_run0_eq (box21991_2_gram2_run32_eq)

private def box21991_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_2_gram2_run32 0 0 0 8 (159238583136644) false).map Grid.toRows)
private def box21991_2_gram2_left : Option (Grid 12) := box21991_2_gram2_leftRows.map Grid.ofRows
private theorem box21991_2_gram2_left_eq : splitChild? row21991Orientation.signs box21991_2_gram2_run32 0 0 0 8 (159238583136644) false = box21991_2_gram2_left := by decide +kernel

private def box21991_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_2_gram2_run32 0 0 0 8 (159238583136644) true).map Grid.toRows)
private def box21991_2_gram2_right : Option (Grid 12) := box21991_2_gram2_rightRows.map Grid.ofRows
private theorem box21991_2_gram2_right_eq : splitChild? row21991Orientation.signs box21991_2_gram2_run32 0 0 0 8 (159238583136644) true = box21991_2_gram2_right := by decide +kernel

private def box21991_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram2_left.bind (run row21991Orientation.signs 16 0x54ba54a9a9b894b898b795b7b4a7b49797b574b5b47597549583548198408130))).map Grid.toRows)
private def box21991_2_gram3_run0 : Option (Grid 12) := box21991_2_gram3_run0Rows.map Grid.ofRows
private theorem box21991_2_gram3_run0_eq : (box21991_2_gram2_left.bind (run row21991Orientation.signs 16 0x54ba54a9a9b894b898b795b7b4a7b49797b574b5b47597549583548198408130)) = box21991_2_gram3_run0 := by decide +kernel

private theorem box21991_2_gram3_run : box21991_2_gram2_left.bind (run row21991Orientation.signs 16 0x54ba54a9a9b894b898b795b7b4a7b49797b574b5b47597549583548198408130) = box21991_2_gram3_run0 :=
  box21991_2_gram3_run0_eq

def box21991_2_gram3 : Tree 12 := .close 16 0x54ba54a9a9b894b898b795b7b4a7b49797b574b5b47597549583548198408130
private theorem box21991_2_gram3_checked : box21991_2_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21991_2_gram3_run (by decide +kernel)

private def box21991_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_2_gram2_right.bind (run row21991Orientation.signs 19 0x54a9a5b795b794b754b7b4a774b59754753232a0b490946074ba54ba90a3b490a087b084b083))).map Grid.toRows)
private def box21991_2_gram4_run0 : Option (Grid 12) := box21991_2_gram4_run0Rows.map Grid.ofRows
private theorem box21991_2_gram4_run0_eq : (box21991_2_gram2_right.bind (run row21991Orientation.signs 19 0x54a9a5b795b794b754b7b4a774b59754753232a0b490946074ba54ba90a3b490a087b084b083)) = box21991_2_gram4_run0 := by decide +kernel

private theorem box21991_2_gram4_run : box21991_2_gram2_right.bind (run row21991Orientation.signs 19 0x54a9a5b795b794b754b7b4a774b59754753232a0b490946074ba54ba90a3b490a087b084b083) = box21991_2_gram4_run0 :=
  box21991_2_gram4_run0_eq

def box21991_2_gram4 : Tree 12 := .close 19 0x54a9a5b795b794b754b7b4a774b59754753232a0b490946074ba54ba90a3b490a087b084b083
private theorem box21991_2_gram4_checked : box21991_2_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box21991_2_gram4_run (by decide +kernel)

def box21991_2_gram2 : Tree 12 := .split 38 0x54b7b4a780a774b59485a0949583b4a774b59485985498b7a5b795b754b7b4a774b597a39762753276a2a690321073b854b7b4a774b5a094a0b7b4a7a08774b5b375b05492a3a27321535481 0 8 (159238583136644) box21991_2_gram3 box21991_2_gram4
private theorem box21991_2_gram2_checked : box21991_2_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_2_gram2_run box21991_2_gram2_left_eq box21991_2_gram2_right_eq box21991_2_gram3_checked box21991_2_gram4_checked

def box21991_2_gram0 : Tree 12 := .split 104 0x85b754b7b4a774b576a2976275325481321073b885b754b7b4a774b5b37570b4b084b05492a3a273215373b854b7b4a774b5b37575325481321073b885b754b7b4a774b5b475b375753254812130321073b885b754b7b4a774b5b475b375215376a275325481a6902130321073b885b754b7b4a77485b375a07275322130321073b885b7b375215375322130321073b8b375215375322130321073b8b375b083a27321532130321073b8b4a5b375a08421535481805150212130321097baa5b785b7a587738521533251946021303210 0 7 (142993500830511) box21991_2_gram1 box21991_2_gram2
private theorem box21991_2_gram0_checked : box21991_2_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_2_start = true :=
  Tree.checkToFrom_split_eq box21991_2_gram0_run box21991_2_gram0_left_eq box21991_2_gram0_right_eq box21991_2_gram1_checked box21991_2_gram2_checked

def box21991_2 : CoherenceTree 12 := .box box21991_2_gram0

theorem box21991_2_checked : box21991_2.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21991_2_gram0)
    box21991_2_start_eq box21991_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

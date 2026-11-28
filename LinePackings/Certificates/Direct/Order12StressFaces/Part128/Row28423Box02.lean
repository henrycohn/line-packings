module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box28423_2_start : Option (Grid 12) := box28423_2_startRows.map Grid.ofRows
private theorem box28423_2_start_eq : (some (angleStart row28423Pattern row28423Cuts (206743370393976, 207482242207841))) = box28423_2_start := by decide +kernel

private def box28423_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_2_start.bind (run row28423Orientation.signs 32 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087a0b4b284b9a3a841829042803280a140b0989276a0b4a194a094b084a974b9a3769282907480b09842979276b4a5a974b483b083b963ba538143a04390438043))).map Grid.toRows)
private def box28423_2_gram0_run0 : Option (Grid 12) := box28423_2_gram0_run0Rows.map Grid.ofRows
private theorem box28423_2_gram0_run0_eq : (box28423_2_start.bind (run row28423Orientation.signs 32 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087a0b4b284b9a3a841829042803280a140b0989276a0b4a194a094b084a974b9a3769282907480b09842979276b4a5a974b483b083b963ba538143a04390438043)) = box28423_2_gram0_run0 := by decide +kernel

private def box28423_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_2_gram0_run0.bind (run row28423Orientation.signs 32 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087))).map Grid.toRows)
private def box28423_2_gram0_run32 : Option (Grid 12) := box28423_2_gram0_run32Rows.map Grid.ofRows
private theorem box28423_2_gram0_run32_eq : (box28423_2_gram0_run0.bind (run row28423Orientation.signs 32 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087)) = box28423_2_gram0_run32 := by decide +kernel

private def box28423_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_2_gram0_run32.bind (run row28423Orientation.signs 10 0x842042bab498a287b296a2b3b9a3b2639281a841))).map Grid.toRows)
private def box28423_2_gram0_run64 : Option (Grid 12) := box28423_2_gram0_run64Rows.map Grid.ofRows
private theorem box28423_2_gram0_run64_eq : (box28423_2_gram0_run32.bind (run row28423Orientation.signs 10 0x842042bab498a287b296a2b3b9a3b2639281a841)) = box28423_2_gram0_run64 := by decide +kernel

private theorem box28423_2_gram0_run : box28423_2_start.bind (run row28423Orientation.signs 74 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087a0b4b284b9a3a841829042803280a140b0989276a0b4a194a094b084a974b9a3769282907480b09842979276b4a5a974b483b083b963ba538143a04390438043) = box28423_2_gram0_run64 :=
  run_from_eq row28423Orientation.signs 32 42 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087a0b4b284b9a3a841829042803280a140b0989276a0b4a194a094b084a974b9a3769282907480b09842979276b4a5a974b483b083b963ba538143a04390438043 box28423_2_gram0_run0_eq (run_from_eq row28423Orientation.signs 32 10 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087 box28423_2_gram0_run32_eq (box28423_2_gram0_run64_eq))

def box28423_2_gram0 : Tree 12 := .close 74 0x842042bab498a287b296a2b3b9a3b2639281a8418290a19032802180a94082a7a0879276a2b3b2637692928042803280a84082a7a087a0b4a2b3b263a8413280b49882a7a1b5a194a2b3b9a3b263a940b198a087a0b4b284b9a3a841829042803280a140b0989276a0b4a194a094b084a974b9a3769282907480b09842979276b4a5a974b483b083b963ba538143a04390438043
private theorem box28423_2_gram0_checked : box28423_2_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_2_start = true :=
  Tree.checkToFrom_close_eq box28423_2_gram0_run (by decide +kernel)

def box28423_2 : CoherenceTree 12 := .box box28423_2_gram0

theorem box28423_2_checked : box28423_2.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box28423_2_gram0)
    box28423_2_start_eq box28423_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

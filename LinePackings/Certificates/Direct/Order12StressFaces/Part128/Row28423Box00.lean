module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box28423_0_start : Option (Grid 12) := box28423_0_startRows.map Grid.ofRows
private theorem box28423_0_start_eq : (some (angleStart row28423Pattern row28423Cuts (203787883138514, 205265626766245))) = box28423_0_start := by decide +kernel

private def box28423_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_0_start.bind (run row28423Orientation.signs 32 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a3769282917091a8412190a140b498b198b0989276a0b471a4a194a094b084a974b9a374802130b098b4a5b0657184a97465b36093b483ba538143a0439043804374904290))).map Grid.toRows)
private def box28423_0_gram0_run0 : Option (Grid 12) := box28423_0_gram0_run0Rows.map Grid.ofRows
private theorem box28423_0_gram0_run0_eq : (box28423_0_start.bind (run row28423Orientation.signs 32 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a3769282917091a8412190a140b498b198b0989276a0b471a4a194a094b084a974b9a374802130b098b4a5b0657184a97465b36093b483ba538143a0439043804374904290)) = box28423_0_gram0_run0 := by decide +kernel

private def box28423_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_0_gram0_run0.bind (run row28423Orientation.signs 32 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a376928291))).map Grid.toRows)
private def box28423_0_gram0_run32 : Option (Grid 12) := box28423_0_gram0_run32Rows.map Grid.ofRows
private theorem box28423_0_gram0_run32_eq : (box28423_0_gram0_run0.bind (run row28423Orientation.signs 32 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a376928291)) = box28423_0_gram0_run32 := by decide +kernel

private def box28423_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_0_gram0_run32.bind (run row28423Orientation.signs 1 0x32b6))).map Grid.toRows)
private def box28423_0_gram0_run64 : Option (Grid 12) := box28423_0_gram0_run64Rows.map Grid.ofRows
private theorem box28423_0_gram0_run64_eq : (box28423_0_gram0_run32.bind (run row28423Orientation.signs 1 0x32b6)) = box28423_0_gram0_run64 := by decide +kernel

private theorem box28423_0_gram0_run : box28423_0_start.bind (run row28423Orientation.signs 65 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a3769282917091a8412190a140b498b198b0989276a0b471a4a194a094b084a974b9a374802130b098b4a5b0657184a97465b36093b483ba538143a0439043804374904290) = box28423_0_gram0_run64 :=
  run_from_eq row28423Orientation.signs 32 33 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a3769282917091a8412190a140b498b198b0989276a0b471a4a194a094b084a974b9a374802130b098b4a5b0657184a97465b36093b483ba538143a0439043804374904290 box28423_0_gram0_run0_eq (run_from_eq row28423Orientation.signs 32 1 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a376928291 box28423_0_gram0_run32_eq (box28423_0_gram0_run64_eq))

def box28423_0_gram0 : Tree 12 := .close 65 0x32b6b2a4b384a2b3b263ba53b4a042803280ba40a34082a7a087a0b4b284a29182917091a841a19021904280a940a840b498a0879276a1b5a0b471a4b9a3769282917091a8412190a140b498b198b0989276a0b471a4a194a094b084a974b9a374802130b098b4a5b0657184a97465b36093b483ba538143a0439043804374904290
private theorem box28423_0_gram0_checked : box28423_0_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_0_start = true :=
  Tree.checkToFrom_close_eq box28423_0_gram0_run (by decide +kernel)

def box28423_0 : CoherenceTree 12 := .box box28423_0_gram0

theorem box28423_0_checked : box28423_0.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box28423_0_gram0)
    box28423_0_start_eq box28423_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

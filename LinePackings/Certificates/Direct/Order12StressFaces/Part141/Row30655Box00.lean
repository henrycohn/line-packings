module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30655 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30655_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30655Pattern row30655Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30655_0_start : Option (Grid 12) := box30655_0_startRows.map Grid.ofRows
private theorem box30655_0_start_eq : (some (angleStart row30655Pattern row30655Cuts (203787883138514, 205265626766245))) = box30655_0_start := by decide +kernel

private def box30655_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_0_start.bind (run row30655Orientation.signs 32 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4b19481b3b1434371b431a185918573b1437181b581b3b15373b13120329532105296a8b598b592a421a4b17495ba63b964a953b842a7a8b695b692a6b1a571a4))).map Grid.toRows)
private def box30655_0_gram0_run0 : Option (Grid 12) := box30655_0_gram0_run0Rows.map Grid.ofRows
private theorem box30655_0_gram0_run0_eq : (box30655_0_start.bind (run row30655Orientation.signs 32 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4b19481b3b1434371b431a185918573b1437181b581b3b15373b13120329532105296a8b598b592a421a4b17495ba63b964a953b842a7a8b695b692a6b1a571a4)) = box30655_0_gram0_run0 := by decide +kernel

private def box30655_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_0_gram0_run0.bind (run row30655Orientation.signs 32 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4))).map Grid.toRows)
private def box30655_0_gram0_run32 : Option (Grid 12) := box30655_0_gram0_run32Rows.map Grid.ofRows
private theorem box30655_0_gram0_run32_eq : (box30655_0_gram0_run0.bind (run row30655Orientation.signs 32 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4)) = box30655_0_gram0_run32 := by decide +kernel

private def box30655_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_0_gram0_run32.bind (run row30655Orientation.signs 9 0x634243a1643131203210438732b561b531b5))).map Grid.toRows)
private def box30655_0_gram0_run64 : Option (Grid 12) := box30655_0_gram0_run64Rows.map Grid.ofRows
private theorem box30655_0_gram0_run64_eq : (box30655_0_gram0_run32.bind (run row30655Orientation.signs 9 0x634243a1643131203210438732b561b531b5)) = box30655_0_gram0_run64 := by decide +kernel

private theorem box30655_0_gram0_run : box30655_0_start.bind (run row30655Orientation.signs 73 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4b19481b3b1434371b431a185918573b1437181b581b3b15373b13120329532105296a8b598b592a421a4b17495ba63b964a953b842a7a8b695b692a6b1a571a4) = box30655_0_gram0_run64 :=
  run_from_eq row30655Orientation.signs 32 41 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4b19481b3b1434371b431a185918573b1437181b581b3b15373b13120329532105296a8b598b592a421a4b17495ba63b964a953b842a7a8b695b692a6b1a571a4 box30655_0_gram0_run0_eq (run_from_eq row30655Orientation.signs 32 9 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4 box30655_0_gram0_run32_eq (box30655_0_gram0_run64_eq))

def box30655_0_gram0 : Tree 12 := .close 73 0x634243a1643131203210438732b561b531b5b3956395b295a18521a481b39253b153b143614373b18451a34153413120321064b954b9438731b563953295a185b19481b373b153b18451b431312054b921a4b19481b3b1434371b431a185918573b1437181b581b3b15373b13120329532105296a8b598b592a421a4b17495ba63b964a953b842a7a8b695b692a6b1a571a4
private theorem box30655_0_gram0_checked : box30655_0_gram0.checkToFrom row30655Orientation.signs (fun _ => false) box30655_0_start = true :=
  Tree.checkToFrom_close_eq box30655_0_gram0_run (by decide +kernel)

def box30655_0 : CoherenceTree 12 := .box box30655_0_gram0

theorem box30655_0_checked : box30655_0.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30655Pattern) (s := row30655Orientation.signs) (cuts := row30655Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30655_0_gram0)
    box30655_0_start_eq box30655_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

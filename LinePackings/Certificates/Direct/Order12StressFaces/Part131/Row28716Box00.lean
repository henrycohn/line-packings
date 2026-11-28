module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (203787883138514, 206743370393976)))).map Grid.toRows)
private def box28716_0_start : Option (Grid 12) := box28716_0_startRows.map Grid.ofRows
private theorem box28716_0_start_eq : (some (angleStart row28716Pattern row28716Cuts (203787883138514, 206743370393976))) = box28716_0_start := by decide +kernel

private def box28716_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_0_start.bind (run row28716Orientation.signs 32 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b6327632913282917091927182719721719021909170731032106397329773929072763270919721219073103210639732972197b287b783b2837392709273829072829170919271827197217621632171902190321061a82197709290727691709197212190))).map Grid.toRows)
private def box28716_0_gram0_run0 : Option (Grid 12) := box28716_0_gram0_run0Rows.map Grid.ofRows
private theorem box28716_0_gram0_run0_eq : (box28716_0_start.bind (run row28716Orientation.signs 32 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b6327632913282917091927182719721719021909170731032106397329773929072763270919721219073103210639732972197b287b783b2837392709273829072829170919271827197217621632171902190321061a82197709290727691709197212190)) = box28716_0_gram0_run0 := by decide +kernel

private def box28716_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_0_gram0_run0.bind (run row28716Orientation.signs 32 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b632763291328291709192718271972171902190917073103210639732977392907276327091))).map Grid.toRows)
private def box28716_0_gram0_run32 : Option (Grid 12) := box28716_0_gram0_run32Rows.map Grid.ofRows
private theorem box28716_0_gram0_run32_eq : (box28716_0_gram0_run0.bind (run row28716Orientation.signs 32 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b632763291328291709192718271972171902190917073103210639732977392907276327091)) = box28716_0_gram0_run32 := by decide +kernel

private def box28716_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_0_gram0_run32.bind (run row28716Orientation.signs 3 0xb165b174b732))).map Grid.toRows)
private def box28716_0_gram0_run64 : Option (Grid 12) := box28716_0_gram0_run64Rows.map Grid.ofRows
private theorem box28716_0_gram0_run64_eq : (box28716_0_gram0_run32.bind (run row28716Orientation.signs 3 0xb165b174b732)) = box28716_0_gram0_run64 := by decide +kernel

private theorem box28716_0_gram0_run : box28716_0_start.bind (run row28716Orientation.signs 67 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b6327632913282917091927182719721719021909170731032106397329773929072763270919721219073103210639732972197b287b783b2837392709273829072829170919271827197217621632171902190321061a82197709290727691709197212190) = box28716_0_gram0_run64 :=
  run_from_eq row28716Orientation.signs 32 35 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b6327632913282917091927182719721719021909170731032106397329773929072763270919721219073103210639732972197b287b783b2837392709273829072829170919271827197217621632171902190321061a82197709290727691709197212190 box28716_0_gram0_run0_eq (run_from_eq row28716Orientation.signs 32 3 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b632763291328291709192718271972171902190917073103210639732977392907276327091 box28716_0_gram0_run32_eq (box28716_0_gram0_run64_eq))

def box28716_0_gram0 : Tree 12 := .close 67 0xb165b174b732b632b132719032106397329761972197b287b763b263b6539072b6327632913282917091927182719721719021909170731032106397329773929072763270919721219073103210639732972197b287b783b2837392709273829072829170919271827197217621632171902190321061a82197709290727691709197212190
private theorem box28716_0_gram0_checked : box28716_0_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_0_start = true :=
  Tree.checkToFrom_close_eq box28716_0_gram0_run (by decide +kernel)

def box28716_0 : CoherenceTree 12 := .box box28716_0_gram0

theorem box28716_0_checked : box28716_0.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (203787883138514, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 206743370393976)) (t := box28716_0_gram0)
    box28716_0_start_eq box28716_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

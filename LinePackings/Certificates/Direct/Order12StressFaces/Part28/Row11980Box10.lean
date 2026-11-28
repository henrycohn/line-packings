module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box11980_10_start : Option (Grid 12) := box11980_10_startRows.map Grid.ofRows
private theorem box11980_10_start_eq : (some (angleStart row11980Pattern row11980Cuts (208221114021707, 209698857649439))) = box11980_10_start := by decide +kernel

private def box11980_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_10_start.bind (run row11980Orientation.signs 32 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7a7b6a3b6a376a194917261727632a7b6a976927632769672b3726372763292712130a3b7a7b692b6b376b2763276927596b36173b2637263b372637276323270))).map Grid.toRows)
private def box11980_10_gram0_run0 : Option (Grid 12) := box11980_10_gram0_run0Rows.map Grid.ofRows
private theorem box11980_10_gram0_run0_eq : (box11980_10_start.bind (run row11980Orientation.signs 32 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7a7b6a3b6a376a194917261727632a7b6a976927632769672b3726372763292712130a3b7a7b692b6b376b2763276927596b36173b2637263b372637276323270)) = box11980_10_gram0_run0 := by decide +kernel

private def box11980_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_10_gram0_run0.bind (run row11980Orientation.signs 16 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7))).map Grid.toRows)
private def box11980_10_gram0_run32 : Option (Grid 12) := box11980_10_gram0_run32Rows.map Grid.ofRows
private theorem box11980_10_gram0_run32_eq : (box11980_10_gram0_run0.bind (run row11980Orientation.signs 16 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7)) = box11980_10_gram0_run32 := by decide +kernel

private theorem box11980_10_gram0_run : box11980_10_start.bind (run row11980Orientation.signs 48 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7a7b6a3b6a376a194917261727632a7b6a976927632769672b3726372763292712130a3b7a7b692b6b376b2763276927596b36173b2637263b372637276323270) = box11980_10_gram0_run32 :=
  run_from_eq row11980Orientation.signs 32 16 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7a7b6a3b6a376a194917261727632a7b6a976927632769672b3726372763292712130a3b7a7b692b6b376b2763276927596b36173b2637263b372637276323270 box11980_10_gram0_run0_eq (box11980_10_gram0_run32_eq)

def box11980_10_gram0 : Tree 12 := .close 48 0x21979276217672a591a461a3a183a763a263816363a1a671a271a361a23161a7a7b6a3b6a376a194917261727632a7b6a976927632769672b3726372763292712130a3b7a7b692b6b376b2763276927596b36173b2637263b372637276323270
private theorem box11980_10_gram0_checked : box11980_10_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_10_start = true :=
  Tree.checkToFrom_close_eq box11980_10_gram0_run (by decide +kernel)

def box11980_10 : CoherenceTree 12 := .box box11980_10_gram0

theorem box11980_10_checked : box11980_10.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box11980_10_gram0)
    box11980_10_start_eq box11980_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

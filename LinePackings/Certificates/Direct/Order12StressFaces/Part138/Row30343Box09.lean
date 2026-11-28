module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.box30343_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.box30343_9_gram24

/-! # Gram checks for row 30343 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30343_9_gram0 : Tree 12 := .split 8 0x74ba6398ba8671b4b154719354b17230 1 7 (-80417615767118) box30343_9_gram1 box30343_9_gram24
private theorem box30343_9_gram0_checked : box30343_9_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_start = true :=
  Tree.checkToFrom_split_eq box30343_9_gram0_run box30343_9_gram0_left_eq box30343_9_gram0_right_eq box30343_9_gram1_checked box30343_9_gram24_checked

def box30343_9 : CoherenceTree 12 := .box box30343_9_gram0

theorem box30343_9_checked : box30343_9.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30343_9_gram0)
    box30343_9_start_eq box30343_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

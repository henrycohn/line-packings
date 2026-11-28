module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.box30597_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.box30597_9_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09.box30597_9_gram32

/-! # Gram checks for row 30597 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30597_9_gram28 : Tree 12 := .split 2 0xb1a581a5 1 2 (112960573210077) box30597_9_gram29 box30597_9_gram32
private theorem box30597_9_gram28_checked : box30597_9_gram28.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30597_9_gram28_run box30597_9_gram28_left_eq box30597_9_gram28_right_eq box30597_9_gram29_checked box30597_9_gram32_checked

def box30597_9_gram0 : Tree 12 := .split 9 0xa675a475a17521757154a7b2b5a254712160 1 10 (136386411374966) box30597_9_gram1 box30597_9_gram28
private theorem box30597_9_gram0_checked : box30597_9_gram0.checkToFrom row30597Orientation.signs (fun _ => false) box30597_9_start = true :=
  Tree.checkToFrom_split_eq box30597_9_gram0_run box30597_9_gram0_left_eq box30597_9_gram0_right_eq box30597_9_gram1_checked box30597_9_gram28_checked

def box30597_9 : CoherenceTree 12 := .box box30597_9_gram0

theorem box30597_9_checked : box30597_9.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30597Pattern) (s := row30597Orientation.signs) (cuts := row30597Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30597_9_gram0)
    box30597_9_start_eq box30597_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

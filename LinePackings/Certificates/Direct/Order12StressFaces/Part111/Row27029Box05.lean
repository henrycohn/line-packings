module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.box27029_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box05.box27029_5_gram28

/-! # Gram checks for row 27029 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_5_gram0 : Tree 12 := .split 5 0x54103210502121508271 1 11 (116345879972849) box27029_5_gram1 box27029_5_gram28
private theorem box27029_5_gram0_checked : box27029_5_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_5_start = true :=
  Tree.checkToFrom_split_eq box27029_5_gram0_run box27029_5_gram0_left_eq box27029_5_gram0_right_eq box27029_5_gram1_checked box27029_5_gram28_checked

def box27029_5 : CoherenceTree 12 := .box box27029_5_gram0

theorem box27029_5_checked : box27029_5.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27029_5_gram0)
    box27029_5_start_eq box27029_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

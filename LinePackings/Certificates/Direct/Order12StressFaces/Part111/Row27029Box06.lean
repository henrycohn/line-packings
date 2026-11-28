module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.box27029_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.box27029_6_gram34

/-! # Gram checks for row 27029 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_6_gram0 : Tree 12 := .split 7 0x54103210a05150212150a3b58271 1 11 (117530689587940) box27029_6_gram1 box27029_6_gram34
private theorem box27029_6_gram0_checked : box27029_6_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_start = true :=
  Tree.checkToFrom_split_eq box27029_6_gram0_run box27029_6_gram0_left_eq box27029_6_gram0_right_eq box27029_6_gram1_checked box27029_6_gram34_checked

def box27029_6 : CoherenceTree 12 := .box box27029_6_gram0

theorem box27029_6_checked : box27029_6.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27029_6_gram0)
    box27029_6_start_eq box27029_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

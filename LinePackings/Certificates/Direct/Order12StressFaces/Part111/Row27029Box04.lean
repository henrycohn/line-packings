module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.box27029_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box04.box27029_4_gram26

/-! # Gram checks for row 27029 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_4_gram0 : Tree 12 := .split 4 0x5410321050212150 1 11 (115189657114435) box27029_4_gram1 box27029_4_gram26
private theorem box27029_4_gram0_checked : box27029_4_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_4_start = true :=
  Tree.checkToFrom_split_eq box27029_4_gram0_run box27029_4_gram0_left_eq box27029_4_gram0_right_eq box27029_4_gram1_checked box27029_4_gram26_checked

def box27029_4 : CoherenceTree 12 := .box box27029_4_gram0

theorem box27029_4_checked : box27029_4.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27029_4_gram0)
    box27029_4_start_eq box27029_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

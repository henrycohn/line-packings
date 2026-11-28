module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.box27516_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01.box27516_1_gram20

/-! # Gram checks for row 27516 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_1_gram0 : Tree 12 := .split 1 0x9184 5 9 (-103062038238759) box27516_1_gram1 box27516_1_gram20
private theorem box27516_1_gram0_checked : box27516_1_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_1_start = true :=
  Tree.checkToFrom_split_eq box27516_1_gram0_run box27516_1_gram0_left_eq box27516_1_gram0_right_eq box27516_1_gram1_checked box27516_1_gram20_checked

def box27516_1 : CoherenceTree 12 := .box box27516_1_gram0

theorem box27516_1_checked : box27516_1.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27516_1_gram0)
    box27516_1_start_eq box27516_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

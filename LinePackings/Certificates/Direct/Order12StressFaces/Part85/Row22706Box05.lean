module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.box22706_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05.box22706_5_gram16

/-! # Gram checks for row 22706 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_5_gram0 : Tree 12 := .split 13 0x2153213032102153857153717351325185316490439021303210 4 5 (114756288986714) box22706_5_gram1 box22706_5_gram16
private theorem box22706_5_gram0_checked : box22706_5_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_5_start = true :=
  Tree.checkToFrom_split_eq box22706_5_gram0_run box22706_5_gram0_left_eq box22706_5_gram0_right_eq box22706_5_gram1_checked box22706_5_gram16_checked

def box22706_5 : CoherenceTree 12 := .box box22706_5_gram0

theorem box22706_5_checked : box22706_5.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22706_5_gram0)
    box22706_5_start_eq box22706_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

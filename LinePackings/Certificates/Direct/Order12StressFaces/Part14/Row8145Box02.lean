module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.box8145_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.box8145_2_gram32

/-! # Gram checks for row 8145 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_2_gram0 : Tree 12 := .split 13 0x85b9b5a9a9b82140b8a9a9b84021b8a9a9b8b5987598b8975142 1 5 (50210988201028) box8145_2_gram1 box8145_2_gram32
private theorem box8145_2_gram0_checked : box8145_2_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_start = true :=
  Tree.checkToFrom_split_eq box8145_2_gram0_run box8145_2_gram0_left_eq box8145_2_gram0_right_eq box8145_2_gram1_checked box8145_2_gram32_checked

def box8145_2 : CoherenceTree 12 := .box box8145_2_gram0

theorem box8145_2_checked : box8145_2.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box8145_2_gram0)
    box8145_2_start_eq box8145_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

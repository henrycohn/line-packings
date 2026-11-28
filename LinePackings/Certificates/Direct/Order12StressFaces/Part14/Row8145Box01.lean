module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.box8145_1_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.box8145_1_gram32

/-! # Gram checks for row 8145 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_1_gram0 : Tree 12 := .split 4 0xa9b521404021b598 1 5 (48486874265651) box8145_1_gram1 box8145_1_gram32
private theorem box8145_1_gram0_checked : box8145_1_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_start = true :=
  Tree.checkToFrom_split_eq box8145_1_gram0_run box8145_1_gram0_left_eq box8145_1_gram0_right_eq box8145_1_gram1_checked box8145_1_gram32_checked

def box8145_1 : CoherenceTree 12 := .box box8145_1_gram0

theorem box8145_1_checked : box8145_1.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box8145_1_gram0)
    box8145_1_start_eq box8145_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

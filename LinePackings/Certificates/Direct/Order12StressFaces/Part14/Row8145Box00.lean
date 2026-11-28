module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.box8145_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.box8145_0_gram30

/-! # Gram checks for row 8145 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_0_gram0 : Tree 12 := .split 7 0x214085b9b5a9a7b8b598a9854021 1 5 (46789105062251) box8145_0_gram1 box8145_0_gram30
private theorem box8145_0_gram0_checked : box8145_0_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_start = true :=
  Tree.checkToFrom_split_eq box8145_0_gram0_run box8145_0_gram0_left_eq box8145_0_gram0_right_eq box8145_0_gram1_checked box8145_0_gram30_checked

def box8145_0 : CoherenceTree 12 := .box box8145_0_gram0

theorem box8145_0_checked : box8145_0.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box8145_0_gram0)
    box8145_0_start_eq box8145_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

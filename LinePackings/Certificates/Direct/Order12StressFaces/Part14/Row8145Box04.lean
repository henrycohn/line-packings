module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.box8145_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.box8145_4_gram30

/-! # Gram checks for row 8145 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_4_gram0 : Tree 12 := .split 18 0x2140a9b8a7b8a798b5984021214097ba85ba85b9b8a9b5a9a9b8b8a9a9b8b598b8979042 1 5 (53740016632864) box8145_4_gram1 box8145_4_gram30
private theorem box8145_4_gram0_checked : box8145_4_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_start = true :=
  Tree.checkToFrom_split_eq box8145_4_gram0_run box8145_4_gram0_left_eq box8145_4_gram0_right_eq box8145_4_gram1_checked box8145_4_gram30_checked

def box8145_4 : CoherenceTree 12 := .box box8145_4_gram0

theorem box8145_4_checked : box8145_4.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box8145_4_gram0)
    box8145_4_start_eq box8145_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

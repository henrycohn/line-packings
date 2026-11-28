module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.box8145_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.box8145_3_gram30

/-! # Gram checks for row 8145 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_3_gram0 : Tree 12 := .split 25 0xa9b8b8a9a9b885b9b8a9b5a9a9b8a7b8b8a997ba85baa9b8a798b598214097ba85bab8a9a9b8b598b8975142904240212140 1 5 (51961886253140) box8145_3_gram1 box8145_3_gram30
private theorem box8145_3_gram0_checked : box8145_3_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_start = true :=
  Tree.checkToFrom_split_eq box8145_3_gram0_run box8145_3_gram0_left_eq box8145_3_gram0_right_eq box8145_3_gram1_checked box8145_3_gram30_checked

def box8145_3 : CoherenceTree 12 := .box box8145_3_gram0

theorem box8145_3_checked : box8145_3.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box8145_3_gram0)
    box8145_3_start_eq box8145_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

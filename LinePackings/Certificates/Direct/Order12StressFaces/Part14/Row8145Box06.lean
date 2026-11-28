module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.box8145_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.box8145_6_gram30

/-! # Gram checks for row 8145 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_6_gram0 : Tree 12 := .split 22 0x85a9a9b897b8b8a9a9b8a7b885bab8a9a9b8a798b59885bab8a9a9b8b598214097ba85bab8a9a98551424021 1 5 (57379812656762) box8145_6_gram1 box8145_6_gram30
private theorem box8145_6_gram0_checked : box8145_6_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_start = true :=
  Tree.checkToFrom_split_eq box8145_6_gram0_run box8145_6_gram0_left_eq box8145_6_gram0_right_eq box8145_6_gram1_checked box8145_6_gram30_checked

def box8145_6 : CoherenceTree 12 := .box box8145_6_gram0

theorem box8145_6_checked : box8145_6.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box8145_6_gram0)
    box8145_6_start_eq box8145_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

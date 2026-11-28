module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.box8145_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.box8145_5_gram30

/-! # Gram checks for row 8145 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_5_gram0 : Tree 12 := .split 29 0x85a9a9b8b8a9a9b8a7b8b8a9a9b8b8a9a9b885bab8a9a9b8a798b59897ba85bab8a9a9b8a798b598214097ba85bab89791425142904240212140 1 5 (55545836594040) box8145_5_gram1 box8145_5_gram30
private theorem box8145_5_gram0_checked : box8145_5_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_start = true :=
  Tree.checkToFrom_split_eq box8145_5_gram0_run box8145_5_gram0_left_eq box8145_5_gram0_right_eq box8145_5_gram1_checked box8145_5_gram30_checked

def box8145_5 : CoherenceTree 12 := .box box8145_5_gram0

theorem box8145_5_checked : box8145_5.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box8145_5_gram0)
    box8145_5_start_eq box8145_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

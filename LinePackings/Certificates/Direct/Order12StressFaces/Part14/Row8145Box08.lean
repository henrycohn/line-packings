module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.box8145_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.box8145_8_gram26

/-! # Gram checks for row 8145 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_8_gram0 : Tree 12 := .split 31 0x85a9a9b897b8a798b59897ba85ba75bab8a986a9a9b8a7b8a798b59897ba85bab8a9a9b8a798b5984021214097ba85bab8a9a9b8a798b897514290424021 1 5 (61134146884544) box8145_8_gram1 box8145_8_gram26
private theorem box8145_8_gram0_checked : box8145_8_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_start = true :=
  Tree.checkToFrom_split_eq box8145_8_gram0_run box8145_8_gram0_left_eq box8145_8_gram0_right_eq box8145_8_gram1_checked box8145_8_gram26_checked

def box8145_8 : CoherenceTree 12 := .box box8145_8_gram0

theorem box8145_8_checked : box8145_8.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box8145_8_gram0)
    box8145_8_start_eq box8145_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

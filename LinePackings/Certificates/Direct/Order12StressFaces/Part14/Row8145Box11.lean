module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.box8145_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.box8145_11_gram18

/-! # Gram checks for row 8145 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_11_gram0 : Tree 12 := .split 35 0x85ba75ba86a9b5a985a954a9a9b8a7b897b8a4b8a798b598b46585bab8a9a9b8b598214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9b598a498a98591425142 1 5 (66989040883791) box8145_11_gram1 box8145_11_gram18
private theorem box8145_11_gram0_checked : box8145_11_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_start = true :=
  Tree.checkToFrom_split_eq box8145_11_gram0_run box8145_11_gram0_left_eq box8145_11_gram0_right_eq box8145_11_gram1_checked box8145_11_gram18_checked

def box8145_11 : CoherenceTree 12 := .box box8145_11_gram0

theorem box8145_11_checked : box8145_11.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box8145_11_gram0)
    box8145_11_start_eq box8145_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.box8145_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.box8145_9_gram22

/-! # Gram checks for row 8145 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_9_gram0 : Tree 12 := .split 35 0x85a9a9b8a7b897b8a79897ba85ba75bab8a9a9b8a798b598b8a9b5a9a9b8214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9a9b8a798b598b897934251429042 1 5 (63055486524495) box8145_9_gram1 box8145_9_gram22
private theorem box8145_9_gram0_checked : box8145_9_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_start = true :=
  Tree.checkToFrom_split_eq box8145_9_gram0_run box8145_9_gram0_left_eq box8145_9_gram0_right_eq box8145_9_gram1_checked box8145_9_gram22_checked

def box8145_9 : CoherenceTree 12 := .box box8145_9_gram0

theorem box8145_9_checked : box8145_9.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box8145_9_gram0)
    box8145_9_start_eq box8145_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

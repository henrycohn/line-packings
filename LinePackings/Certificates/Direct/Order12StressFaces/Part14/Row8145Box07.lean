module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.box8145_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.box8145_7_gram26

/-! # Gram checks for row 8145 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8145_7_gram0 : Tree 12 := .split 22 0x97b885a9a9b8a7b885ba75bab8a9b5a9a9b8a798b598b8a9a9b8214097ba85bab8a9b598a985514240212140 1 5 (59242420837233) box8145_7_gram1 box8145_7_gram26
private theorem box8145_7_gram0_checked : box8145_7_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_start = true :=
  Tree.checkToFrom_split_eq box8145_7_gram0_run box8145_7_gram0_left_eq box8145_7_gram0_right_eq box8145_7_gram1_checked box8145_7_gram26_checked

def box8145_7 : CoherenceTree 12 := .box box8145_7_gram0

theorem box8145_7_checked : box8145_7.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box8145_7_gram0)
    box8145_7_start_eq box8145_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

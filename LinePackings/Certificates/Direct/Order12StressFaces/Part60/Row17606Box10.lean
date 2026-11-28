module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.box17606_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.box17606_10_gram16

/-! # Gram checks for row 17606 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17606_10_gram0 : Tree 12 := .split 0 0x0 0 5 (118224929257558) box17606_10_gram1 box17606_10_gram16
private theorem box17606_10_gram0_checked : box17606_10_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_start = true :=
  Tree.checkToFrom_split_eq box17606_10_gram0_run box17606_10_gram0_left_eq box17606_10_gram0_right_eq box17606_10_gram1_checked box17606_10_gram16_checked

def box17606_10 : CoherenceTree 12 := .box box17606_10_gram0

theorem box17606_10_checked : box17606_10.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17606_10_gram0)
    box17606_10_start_eq box17606_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

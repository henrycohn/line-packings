module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box10.box17479_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box10.box17479_10_gram22

/-! # Gram checks for row 17479 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17479_10_gram0 : Tree 12 := .split 6 0x213043813280a875425384b2 1 5 (118224929257558) box17479_10_gram1 box17479_10_gram22
private theorem box17479_10_gram0_checked : box17479_10_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_start = true :=
  Tree.checkToFrom_split_eq box17479_10_gram0_run box17479_10_gram0_left_eq box17479_10_gram0_right_eq box17479_10_gram1_checked box17479_10_gram22_checked

def box17479_10 : CoherenceTree 12 := .box box17479_10_gram0

theorem box17479_10_checked : box17479_10.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17479_10_gram0)
    box17479_10_start_eq box17479_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

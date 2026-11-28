module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.box23973_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.box23973_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box10.box23973_10_gram8

/-! # Gram checks for row 23973 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_10_gram4 : Tree 12 := .split 0 0x0 1 2 (80309217005769) box23973_10_gram5 box23973_10_gram8
private theorem box23973_10_gram4_checked : box23973_10_gram4.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_10_gram4_run box23973_10_gram4_left_eq box23973_10_gram4_right_eq box23973_10_gram5_checked box23973_10_gram8_checked

def box23973_10_gram0 : Tree 12 := .split 45 0x74327032405143215021324021304253405143215021324021402130405143215021324021304253405143215021324021304253405143215021324021304253432132402130321042534321213032104251b041214021303210 0 7 (157712174621300) box23973_10_gram1 box23973_10_gram4
private theorem box23973_10_gram0_checked : box23973_10_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_10_start = true :=
  Tree.checkToFrom_split_eq box23973_10_gram0_run box23973_10_gram0_left_eq box23973_10_gram0_right_eq box23973_10_gram1_checked box23973_10_gram4_checked

def box23973_10 : CoherenceTree 12 := .box box23973_10_gram0

theorem box23973_10_checked : box23973_10.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23973_10_gram0)
    box23973_10_start_eq box23973_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

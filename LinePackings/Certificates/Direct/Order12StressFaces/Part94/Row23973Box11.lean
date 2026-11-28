module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box11.box23973_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box11.box23973_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box11.box23973_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box11.box23973_11_gram20

/-! # Gram checks for row 23973 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_11_gram16 : Tree 12 := .split 0 0x0 1 2 (81178754127437) box23973_11_gram17 box23973_11_gram20
private theorem box23973_11_gram16_checked : box23973_11_gram16.checkToFrom row23973Orientation.signs (fun _ => false) box23973_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23973_11_gram16_run box23973_11_gram16_left_eq box23973_11_gram16_right_eq box23973_11_gram17_checked box23973_11_gram20_checked

def box23973_11_gram6 : Tree 12 := .split 6 0x324021404051432150212130 0 7 (183163882560888) box23973_11_gram7 box23973_11_gram16
private theorem box23973_11_gram6_checked : box23973_11_gram6.checkToFrom row23973Orientation.signs (fun _ => false) box23973_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_11_gram6_run box23973_11_gram6_left_eq box23973_11_gram6_right_eq box23973_11_gram7_checked box23973_11_gram16_checked

def box23973_11_gram0 : Tree 12 := .split 41 0x743270324051432150213240214021304253405143215021324021304253432132402140425340514321502121303240214042534051432150212130324042534321213032104251b0418531214021303210 0 7 (158106651100069) box23973_11_gram1 box23973_11_gram6
private theorem box23973_11_gram0_checked : box23973_11_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_11_start = true :=
  Tree.checkToFrom_split_eq box23973_11_gram0_run box23973_11_gram0_left_eq box23973_11_gram0_right_eq box23973_11_gram1_checked box23973_11_gram6_checked

def box23973_11 : CoherenceTree 12 := .box box23973_11_gram0

theorem box23973_11_checked : box23973_11.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box23973_11_gram0)
    box23973_11_start_eq box23973_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

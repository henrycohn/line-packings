module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.box12184_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.box12184_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.box12184_10_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.box12184_10_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.box12184_10_gram74

/-! # Gram checks for row 12184 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_10_gram52 : Tree 12 := .split 1 0x6052 0 7 (161829528046885) box12184_10_gram53 box12184_10_gram74
private theorem box12184_10_gram52_checked : box12184_10_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram52_run box12184_10_gram52_left_eq box12184_10_gram52_right_eq box12184_10_gram53_checked box12184_10_gram74_checked

def box12184_10_gram32 : Tree 12 := .split 0 0x0 0 5 (161990188302143) box12184_10_gram33 box12184_10_gram52
private theorem box12184_10_gram32_checked : box12184_10_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram32_run box12184_10_gram32_left_eq box12184_10_gram32_right_eq box12184_10_gram33_checked box12184_10_gram52_checked

def box12184_10_gram10 : Tree 12 := .split 2 0xa0526052 0 7 (118224929257558) box12184_10_gram11 box12184_10_gram32
private theorem box12184_10_gram10_checked : box12184_10_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram10_run box12184_10_gram10_left_eq box12184_10_gram10_right_eq box12184_10_gram11_checked box12184_10_gram32_checked

def box12184_10_gram0 : Tree 12 := .split 13 0x321021303210213065b2321072ba86b953a7a2b582b5b26587a3 0 5 (116128698489512) box12184_10_gram1 box12184_10_gram10
private theorem box12184_10_gram0_checked : box12184_10_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_start = true :=
  Tree.checkToFrom_split_eq box12184_10_gram0_run box12184_10_gram0_left_eq box12184_10_gram0_right_eq box12184_10_gram1_checked box12184_10_gram10_checked

def box12184_10 : CoherenceTree 12 := .box box12184_10_gram0

theorem box12184_10_checked : box12184_10.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12184_10_gram0)
    box12184_10_start_eq box12184_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

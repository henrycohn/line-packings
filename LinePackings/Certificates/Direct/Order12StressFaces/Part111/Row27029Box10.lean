module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.box27029_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.box27029_10_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.box27029_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.box27029_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.box27029_10_gram54

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_10_gram15 : Tree 12 := .split 1 0xb051 3 11 (-61277304184871) box27029_10_gram16 box27029_10_gram35
private theorem box27029_10_gram15_checked : box27029_10_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram15_run box27029_10_gram15_left_eq box27029_10_gram15_right_eq box27029_10_gram16_checked box27029_10_gram35_checked

def box27029_10_gram11 : Tree 12 := .split 0 0x0 1 11 (79918250275277) box27029_10_gram12 box27029_10_gram15
private theorem box27029_10_gram11_checked : box27029_10_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram11_run box27029_10_gram11_left_eq box27029_10_gram11_right_eq box27029_10_gram12_checked box27029_10_gram15_checked

def box27029_10_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-98148889505492) box27029_10_gram2 box27029_10_gram11
private theorem box27029_10_gram1_checked : box27029_10_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram1_run box27029_10_gram1_left_eq box27029_10_gram1_right_eq box27029_10_gram2_checked box27029_10_gram11_checked

def box27029_10_gram0 : Tree 12 := .split 7 0x5410a3b5b3528271502121503210 1 11 (122562726221776) box27029_10_gram1 box27029_10_gram54
private theorem box27029_10_gram0_checked : box27029_10_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_start = true :=
  Tree.checkToFrom_split_eq box27029_10_gram0_run box27029_10_gram0_left_eq box27029_10_gram0_right_eq box27029_10_gram1_checked box27029_10_gram54_checked

def box27029_10 : CoherenceTree 12 := .box box27029_10_gram0

theorem box27029_10_checked : box27029_10.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27029_10_gram0)
    box27029_10_start_eq box27029_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.box27928_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.box27928_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.box27928_14_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.box27928_14_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.box27928_14_gram64

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_14_gram3 : Tree 12 := .split 3 0x862182912190 1 6 (63367385360038) box27928_14_gram4 box27928_14_gram11
private theorem box27928_14_gram3_checked : box27928_14_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram3_run box27928_14_gram3_left_eq box27928_14_gram3_right_eq box27928_14_gram4_checked box27928_14_gram11_checked

def box27928_14_gram2 : Tree 12 := .split 0 0x0 1 9 (74288966524605) box27928_14_gram3 box27928_14_gram28
private theorem box27928_14_gram2_checked : box27928_14_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram2_run box27928_14_gram2_left_eq box27928_14_gram2_right_eq box27928_14_gram3_checked box27928_14_gram28_checked

def box27928_14_gram1 : Tree 12 := .split 2 0x82308091 1 6 (97956408461367) box27928_14_gram2 box27928_14_gram51
private theorem box27928_14_gram1_checked : box27928_14_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram1_run box27928_14_gram1_left_eq box27928_14_gram1_right_eq box27928_14_gram2_checked box27928_14_gram51_checked

def box27928_14_gram0 : Tree 12 := .split 3 0x21305263b653 1 9 (115860414218537) box27928_14_gram1 box27928_14_gram64
private theorem box27928_14_gram0_checked : box27928_14_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_start = true :=
  Tree.checkToFrom_split_eq box27928_14_gram0_run box27928_14_gram0_left_eq box27928_14_gram0_right_eq box27928_14_gram1_checked box27928_14_gram64_checked

def box27928_14 : CoherenceTree 12 := .box box27928_14_gram0

theorem box27928_14_checked : box27928_14.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27928_14_gram0)
    box27928_14_start_eq box27928_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

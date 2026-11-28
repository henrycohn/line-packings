module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.box17479_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.box17479_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.box17479_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.box17479_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.box17479_14_gram30

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17479_14_gram6 : Tree 12 := .split 4 0x2130321021302150 0 5 (74288966524605) box17479_14_gram7 box17479_14_gram8
private theorem box17479_14_gram6_checked : box17479_14_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram6_run box17479_14_gram6_left_eq box17479_14_gram6_right_eq box17479_14_gram7_checked box17479_14_gram8_checked

def box17479_14_gram2 : Tree 12 := .split 1 0xa052 1 5 (76870494558632) box17479_14_gram3 box17479_14_gram6
private theorem box17479_14_gram2_checked : box17479_14_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram2_run box17479_14_gram2_left_eq box17479_14_gram2_right_eq box17479_14_gram3_checked box17479_14_gram6_checked

def box17479_14_gram1 : Tree 12 := .split 0 0x0 0 5 (115860414218537) box17479_14_gram2 box17479_14_gram19
private theorem box17479_14_gram1_checked : box17479_14_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram1_run box17479_14_gram1_left_eq box17479_14_gram1_right_eq box17479_14_gram2_checked box17479_14_gram19_checked

def box17479_14_gram0 : Tree 12 := .split 2 0xa8754253 1 5 (121023470286590) box17479_14_gram1 box17479_14_gram30
private theorem box17479_14_gram0_checked : box17479_14_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_start = true :=
  Tree.checkToFrom_split_eq box17479_14_gram0_run box17479_14_gram0_left_eq box17479_14_gram0_right_eq box17479_14_gram1_checked box17479_14_gram30_checked

def box17479_14 : CoherenceTree 12 := .box box17479_14_gram0

theorem box17479_14_checked : box17479_14.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17479_14_gram0)
    box17479_14_start_eq box17479_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

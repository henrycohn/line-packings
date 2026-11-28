module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.box17156_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.box17156_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.box17156_14_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.box17156_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.box17156_14_gram54

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17156_14_gram6 : Tree 12 := .split 0 0x0 1 2 (52932185839835) box17156_14_gram7 box17156_14_gram30
private theorem box17156_14_gram6_checked : box17156_14_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram6_run box17156_14_gram6_left_eq box17156_14_gram6_right_eq box17156_14_gram7_checked box17156_14_gram30_checked

def box17156_14_gram2 : Tree 12 := .split 0 0x0 1 6 (-165176446014548) box17156_14_gram3 box17156_14_gram6
private theorem box17156_14_gram2_checked : box17156_14_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram2_run box17156_14_gram2_left_eq box17156_14_gram2_right_eq box17156_14_gram3_checked box17156_14_gram6_checked

def box17156_14_gram1 : Tree 12 := .split 0 0x0 1 2 (77086009420960) box17156_14_gram2 box17156_14_gram45
private theorem box17156_14_gram1_checked : box17156_14_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram1_run box17156_14_gram1_left_eq box17156_14_gram1_right_eq box17156_14_gram2_checked box17156_14_gram45_checked

def box17156_14_gram0 : Tree 12 := .split 3 0x925473525142 1 6 (-121023470286590) box17156_14_gram1 box17156_14_gram54
private theorem box17156_14_gram0_checked : box17156_14_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_start = true :=
  Tree.checkToFrom_split_eq box17156_14_gram0_run box17156_14_gram0_left_eq box17156_14_gram0_right_eq box17156_14_gram1_checked box17156_14_gram54_checked

def box17156_14 : CoherenceTree 12 := .box box17156_14_gram0

theorem box17156_14_checked : box17156_14.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17156_14_gram0)
    box17156_14_start_eq box17156_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

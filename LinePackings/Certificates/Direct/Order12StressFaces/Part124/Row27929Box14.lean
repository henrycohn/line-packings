module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.box27929_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.box27929_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.box27929_14_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.box27929_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.box27929_14_gram82

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27929_14_gram36 : Tree 12 := .split 3 0x9175957375b3 0 7 (136704771299359) box27929_14_gram37 box27929_14_gram66
private theorem box27929_14_gram36_checked : box27929_14_gram36.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram36_run box27929_14_gram36_left_eq box27929_14_gram36_right_eq box27929_14_gram37_checked box27929_14_gram66_checked

def box27929_14_gram35 : Tree 12 := .split 0 0x0 3 7 (77740127095028) box27929_14_gram36 box27929_14_gram75
private theorem box27929_14_gram35_checked : box27929_14_gram35.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram35_run box27929_14_gram35_left_eq box27929_14_gram35_right_eq box27929_14_gram36_checked box27929_14_gram75_checked

def box27929_14_gram1 : Tree 12 := .split 0 0x0 0 7 (105190711801481) box27929_14_gram2 box27929_14_gram35
private theorem box27929_14_gram1_checked : box27929_14_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram1_run box27929_14_gram1_left_eq box27929_14_gram1_right_eq box27929_14_gram2_checked box27929_14_gram35_checked

def box27929_14_gram0 : Tree 12 := .split 4 0xa784756370926481 3 7 (121726370613165) box27929_14_gram1 box27929_14_gram82
private theorem box27929_14_gram0_checked : box27929_14_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_start = true :=
  Tree.checkToFrom_split_eq box27929_14_gram0_run box27929_14_gram0_left_eq box27929_14_gram0_right_eq box27929_14_gram1_checked box27929_14_gram82_checked

def box27929_14 : CoherenceTree 12 := .box box27929_14_gram0

theorem box27929_14_checked : box27929_14.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27929_14_gram0)
    box27929_14_start_eq box27929_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

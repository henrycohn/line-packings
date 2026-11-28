module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.box19941_0_gram114

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_0_gram4 : Tree 12 := .split 0 0x0 3 11 (-156381920337463) box19941_0_gram5 box19941_0_gram20
private theorem box19941_0_gram4_checked : box19941_0_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram4_run box19941_0_gram4_left_eq box19941_0_gram4_right_eq box19941_0_gram5_checked box19941_0_gram20_checked

def box19941_0_gram3 : Tree 12 := .split 0 0x0 1 11 (61200558828427) box19941_0_gram4 box19941_0_gram61
private theorem box19941_0_gram3_checked : box19941_0_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram3_run box19941_0_gram3_left_eq box19941_0_gram3_right_eq box19941_0_gram4_checked box19941_0_gram61_checked

def box19941_0_gram2 : Tree 12 := .split 1 0x93b8 4 11 (108791239582945) box19941_0_gram3 box19941_0_gram82
private theorem box19941_0_gram2_checked : box19941_0_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram2_run box19941_0_gram2_left_eq box19941_0_gram2_right_eq box19941_0_gram3_checked box19941_0_gram82_checked

def box19941_0_gram1 : Tree 12 := .split 17 0x65326320612042107253605275326032502121303210215321303210215321303210 3 11 (-108791239582945) box19941_0_gram2 box19941_0_gram99
private theorem box19941_0_gram1_checked : box19941_0_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram1_run box19941_0_gram1_left_eq box19941_0_gram1_right_eq box19941_0_gram2_checked box19941_0_gram99_checked

def box19941_0_gram0 : Tree 12 := .split 26 0x21303210215365712130612032106153215360526032502121303210215332102153213032102153213032102153753121303210 1 11 (108791239582945) box19941_0_gram1 box19941_0_gram114
private theorem box19941_0_gram0_checked : box19941_0_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_start = true :=
  Tree.checkToFrom_split_eq box19941_0_gram0_run box19941_0_gram0_left_eq box19941_0_gram0_right_eq box19941_0_gram1_checked box19941_0_gram114_checked

def box19941_0 : CoherenceTree 12 := .box box19941_0_gram0

theorem box19941_0_checked : box19941_0.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (203787883138514, 203972601091980) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 203972601091980)) (t := box19941_0_gram0)
    box19941_0_start_eq box19941_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

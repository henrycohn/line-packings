module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram429
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.box27031_10_gram482

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_10_gram2 : Tree 12 := .split 0 0x0 0 7 (116128698489512) box27031_10_gram3 box27031_10_gram62
private theorem box27031_10_gram2_checked : box27031_10_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram2_run box27031_10_gram2_left_eq box27031_10_gram2_right_eq box27031_10_gram3_checked box27031_10_gram62_checked

def box27031_10_gram209 : Tree 12 := .split 1 0x7320 4 7 (-116128698489512) box27031_10_gram210 box27031_10_gram289
private theorem box27031_10_gram209_checked : box27031_10_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram209_run box27031_10_gram209_left_eq box27031_10_gram209_right_eq box27031_10_gram210_checked box27031_10_gram289_checked

def box27031_10_gram117 : Tree 12 := .split 0 0x0 0 7 (116128698489512) box27031_10_gram118 box27031_10_gram209
private theorem box27031_10_gram117_checked : box27031_10_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram117_run box27031_10_gram117_left_eq box27031_10_gram117_right_eq box27031_10_gram118_checked box27031_10_gram209_checked

def box27031_10_gram1 : Tree 12 := .split 0 0x0 0 10 (-114071338412775) box27031_10_gram2 box27031_10_gram117
private theorem box27031_10_gram1_checked : box27031_10_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram1_run box27031_10_gram1_left_eq box27031_10_gram1_right_eq box27031_10_gram2_checked box27031_10_gram117_checked

def box27031_10_gram353 : Tree 12 := .split 0 0x0 4 7 (-116128698489512) box27031_10_gram354 box27031_10_gram429
private theorem box27031_10_gram353_checked : box27031_10_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram352_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram353_run box27031_10_gram353_left_eq box27031_10_gram353_right_eq box27031_10_gram354_checked box27031_10_gram429_checked

def box27031_10_gram352 : Tree 12 := .split 0 0x0 0 10 (73489340991223) box27031_10_gram353 box27031_10_gram482
private theorem box27031_10_gram352_checked : box27031_10_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram352_run box27031_10_gram352_left_eq box27031_10_gram352_right_eq box27031_10_gram353_checked box27031_10_gram482_checked

def box27031_10_gram0 : Tree 12 := .split 10 0x213042103210213032102130321021303210a083 0 10 (-20290998710776) box27031_10_gram1 box27031_10_gram352
private theorem box27031_10_gram0_checked : box27031_10_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_start = true :=
  Tree.checkToFrom_split_eq box27031_10_gram0_run box27031_10_gram0_left_eq box27031_10_gram0_right_eq box27031_10_gram1_checked box27031_10_gram352_checked

def box27031_10 : CoherenceTree 12 := .box box27031_10_gram0

theorem box27031_10_checked : box27031_10.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27031_10_gram0)
    box27031_10_start_eq box27031_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

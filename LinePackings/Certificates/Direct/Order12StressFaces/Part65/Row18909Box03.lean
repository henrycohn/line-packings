module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.box18909_3_gram212

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_3_gram22 : Tree 12 := .split 1 0x9051 5 9 (-4831910175250) box18909_3_gram23 box18909_3_gram36
private theorem box18909_3_gram22_checked : box18909_3_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram22_run box18909_3_gram22_left_eq box18909_3_gram22_right_eq box18909_3_gram23_checked box18909_3_gram36_checked

def box18909_3_gram21 : Tree 12 := .split 0 0x0 1 9 (80059178814853) box18909_3_gram22 box18909_3_gram73
private theorem box18909_3_gram21_checked : box18909_3_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram21_run box18909_3_gram21_left_eq box18909_3_gram21_right_eq box18909_3_gram22_checked box18909_3_gram73_checked

def box18909_3_gram1 : Tree 12 := .split 15 0x421032107253215321303210215360525021213032102153935121303210 3 9 (-96812799609884) box18909_3_gram2 box18909_3_gram21
private theorem box18909_3_gram1_checked : box18909_3_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram1_run box18909_3_gram1_left_eq box18909_3_gram1_right_eq box18909_3_gram2_checked box18909_3_gram21_checked

def box18909_3_gram141 : Tree 12 := .split 0 0x0 3 9 (-63937605559043) box18909_3_gram142 box18909_3_gram159
private theorem box18909_3_gram141_checked : box18909_3_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram111_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram141_run box18909_3_gram141_left_eq box18909_3_gram141_right_eq box18909_3_gram142_checked box18909_3_gram159_checked

def box18909_3_gram111 : Tree 12 := .split 0 0x0 1 9 (80059178814853) box18909_3_gram112 box18909_3_gram141
private theorem box18909_3_gram111_checked : box18909_3_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram111_run box18909_3_gram111_left_eq box18909_3_gram111_right_eq box18909_3_gram112_checked box18909_3_gram141_checked

def box18909_3_gram196 : Tree 12 := .split 0 0x0 3 9 (-63937605559043) box18909_3_gram197 box18909_3_gram212
private theorem box18909_3_gram196_checked : box18909_3_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram196_run box18909_3_gram196_left_eq box18909_3_gram196_right_eq box18909_3_gram197_checked box18909_3_gram212_checked

def box18909_3_gram190 : Tree 12 := .split 0 0x0 1 9 (80059178814853) box18909_3_gram191 box18909_3_gram196
private theorem box18909_3_gram190_checked : box18909_3_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram190_run box18909_3_gram190_left_eq box18909_3_gram190_right_eq box18909_3_gram191_checked box18909_3_gram196_checked

def box18909_3_gram110 : Tree 12 := .split 0 0x0 5 9 (127855421039961) box18909_3_gram111 box18909_3_gram190
private theorem box18909_3_gram110_checked : box18909_3_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram82_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram110_run box18909_3_gram110_left_eq box18909_3_gram110_right_eq box18909_3_gram111_checked box18909_3_gram190_checked

def box18909_3_gram82 : Tree 12 := .split 18 0x605250218230213042103210215321303210215321303210215321303210215321303210 3 9 (-111046945961444) box18909_3_gram83 box18909_3_gram110
private theorem box18909_3_gram82_checked : box18909_3_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram82_run box18909_3_gram82_left_eq box18909_3_gram82_right_eq box18909_3_gram83_checked box18909_3_gram110_checked

def box18909_3_gram0 : Tree 12 := .split 14 0x21303210215332102153213032102153a17532519531438021303210 5 9 (51961886253140) box18909_3_gram1 box18909_3_gram82
private theorem box18909_3_gram0_checked : box18909_3_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_start = true :=
  Tree.checkToFrom_split_eq box18909_3_gram0_run box18909_3_gram0_left_eq box18909_3_gram0_right_eq box18909_3_gram1_checked box18909_3_gram82_checked

def box18909_3 : CoherenceTree 12 := .box box18909_3_gram0

theorem box18909_3_checked : box18909_3.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18909_3_gram0)
    box18909_3_start_eq box18909_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

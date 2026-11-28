module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram301
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram405
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.box27031_3_gram442

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_3_gram2 : Tree 12 := .split 0 0x0 0 7 (111046945961443) box27031_3_gram3 box27031_3_gram76
private theorem box27031_3_gram2_checked : box27031_3_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram2_run box27031_3_gram2_left_eq box27031_3_gram2_right_eq box27031_3_gram3_checked box27031_3_gram76_checked

def box27031_3_gram225 : Tree 12 := .split 1 0x7320 4 7 (-111046945961444) box27031_3_gram226 box27031_3_gram301
private theorem box27031_3_gram225_checked : box27031_3_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram225_run box27031_3_gram225_left_eq box27031_3_gram225_right_eq box27031_3_gram226_checked box27031_3_gram301_checked

def box27031_3_gram133 : Tree 12 := .split 0 0x0 0 7 (111046945961443) box27031_3_gram134 box27031_3_gram225
private theorem box27031_3_gram133_checked : box27031_3_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram133_run box27031_3_gram133_left_eq box27031_3_gram133_right_eq box27031_3_gram134_checked box27031_3_gram225_checked

def box27031_3_gram1 : Tree 12 := .split 0 0x0 0 10 (-110070659176621) box27031_3_gram2 box27031_3_gram133
private theorem box27031_3_gram1_checked : box27031_3_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram1_run box27031_3_gram1_left_eq box27031_3_gram1_right_eq box27031_3_gram2_checked box27031_3_gram133_checked

def box27031_3_gram347 : Tree 12 := .split 0 0x0 4 7 (-111046945961444) box27031_3_gram348 box27031_3_gram405
private theorem box27031_3_gram347_checked : box27031_3_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram347_run box27031_3_gram347_left_eq box27031_3_gram347_right_eq box27031_3_gram348_checked box27031_3_gram405_checked

def box27031_3_gram346 : Tree 12 := .split 0 0x0 0 10 (80319276002627) box27031_3_gram347 box27031_3_gram442
private theorem box27031_3_gram346_checked : box27031_3_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram346_run box27031_3_gram346_left_eq box27031_3_gram346_right_eq box27031_3_gram347_checked box27031_3_gram442_checked

def box27031_3_gram0 : Tree 12 := .split 6 0x423021303210213032102130 0 10 (-14875691586997) box27031_3_gram1 box27031_3_gram346
private theorem box27031_3_gram0_checked : box27031_3_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_start = true :=
  Tree.checkToFrom_split_eq box27031_3_gram0_run box27031_3_gram0_left_eq box27031_3_gram0_right_eq box27031_3_gram1_checked box27031_3_gram346_checked

def box27031_3 : CoherenceTree 12 := .box box27031_3_gram0

theorem box27031_3_checked : box27031_3.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27031_3_gram0)
    box27031_3_start_eq box27031_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

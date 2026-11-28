module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram279
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.box27031_12_gram488

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_12_gram2 : Tree 12 := .split 0 0x0 0 7 (117589355706549) box27031_12_gram3 box27031_12_gram60
private theorem box27031_12_gram2_checked : box27031_12_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram2_run box27031_12_gram2_left_eq box27031_12_gram2_right_eq box27031_12_gram3_checked box27031_12_gram60_checked

def box27031_12_gram199 : Tree 12 := .split 1 0x7320 4 7 (-117589355706549) box27031_12_gram200 box27031_12_gram279
private theorem box27031_12_gram199_checked : box27031_12_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram107_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram199_run box27031_12_gram199_left_eq box27031_12_gram199_right_eq box27031_12_gram200_checked box27031_12_gram279_checked

def box27031_12_gram107 : Tree 12 := .split 0 0x0 0 7 (117589355706549) box27031_12_gram108 box27031_12_gram199
private theorem box27031_12_gram107_checked : box27031_12_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram107_run box27031_12_gram107_left_eq box27031_12_gram107_right_eq box27031_12_gram108_checked box27031_12_gram199_checked

def box27031_12_gram1 : Tree 12 := .split 0 0x0 0 10 (-115235118601907) box27031_12_gram2 box27031_12_gram107
private theorem box27031_12_gram1_checked : box27031_12_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram1_run box27031_12_gram1_left_eq box27031_12_gram1_right_eq box27031_12_gram2_checked box27031_12_gram107_checked

def box27031_12_gram347 : Tree 12 := .split 0 0x0 4 7 (-117589355706549) box27031_12_gram348 box27031_12_gram431
private theorem box27031_12_gram347_checked : box27031_12_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram347_run box27031_12_gram347_left_eq box27031_12_gram347_right_eq box27031_12_gram348_checked box27031_12_gram431_checked

def box27031_12_gram346 : Tree 12 := .split 0 0x0 0 10 (71475744051560) box27031_12_gram347 box27031_12_gram488
private theorem box27031_12_gram346_checked : box27031_12_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram346_run box27031_12_gram346_left_eq box27031_12_gram346_right_eq box27031_12_gram347_checked box27031_12_gram488_checked

def box27031_12_gram0 : Tree 12 := .split 7 0x213042103210213032102130a083 0 10 (-21879687275173) box27031_12_gram1 box27031_12_gram346
private theorem box27031_12_gram0_checked : box27031_12_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_start = true :=
  Tree.checkToFrom_split_eq box27031_12_gram0_run box27031_12_gram0_left_eq box27031_12_gram0_right_eq box27031_12_gram1_checked box27031_12_gram346_checked

def box27031_12 : CoherenceTree 12 := .box box27031_12_gram0

theorem box27031_12_checked : box27031_12.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27031_12_gram0)
    box27031_12_start_eq box27031_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram354
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.box27031_13_gram490

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_13_gram2 : Tree 12 := .split 0 0x0 0 7 (118321138968950) box27031_13_gram3 box27031_13_gram56
private theorem box27031_13_gram2_checked : box27031_13_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram2_run box27031_13_gram2_left_eq box27031_13_gram2_right_eq box27031_13_gram3_checked box27031_13_gram56_checked

def box27031_13_gram207 : Tree 12 := .split 1 0x7320 4 7 (-118321138968951) box27031_13_gram208 box27031_13_gram285
private theorem box27031_13_gram207_checked : box27031_13_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram207_run box27031_13_gram207_left_eq box27031_13_gram207_right_eq box27031_13_gram208_checked box27031_13_gram285_checked

def box27031_13_gram105 : Tree 12 := .split 0 0x0 0 7 (118321138968950) box27031_13_gram106 box27031_13_gram207
private theorem box27031_13_gram105_checked : box27031_13_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram105_run box27031_13_gram105_left_eq box27031_13_gram105_right_eq box27031_13_gram106_checked box27031_13_gram207_checked

def box27031_13_gram1 : Tree 12 := .split 0 0x0 0 10 (-115820481966094) box27031_13_gram2 box27031_13_gram105
private theorem box27031_13_gram1_checked : box27031_13_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram1_run box27031_13_gram1_left_eq box27031_13_gram1_right_eq box27031_13_gram2_checked box27031_13_gram105_checked

def box27031_13_gram353 : Tree 12 := .split 0 0x0 4 7 (-118321138968951) box27031_13_gram354 box27031_13_gram433
private theorem box27031_13_gram353_checked : box27031_13_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram352_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram353_run box27031_13_gram353_left_eq box27031_13_gram353_right_eq box27031_13_gram354_checked box27031_13_gram433_checked

def box27031_13_gram352 : Tree 12 := .split 0 0x0 0 10 (70458525772864) box27031_13_gram353 box27031_13_gram490
private theorem box27031_13_gram352_checked : box27031_13_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram352_run box27031_13_gram352_left_eq box27031_13_gram352_right_eq box27031_13_gram353_checked box27031_13_gram490_checked

def box27031_13_gram0 : Tree 12 := .split 9 0x42302130321021303210213032102130a083 0 10 (-22680978096615) box27031_13_gram1 box27031_13_gram352
private theorem box27031_13_gram0_checked : box27031_13_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_start = true :=
  Tree.checkToFrom_split_eq box27031_13_gram0_run box27031_13_gram0_left_eq box27031_13_gram0_right_eq box27031_13_gram1_checked box27031_13_gram352_checked

def box27031_13 : CoherenceTree 12 := .box box27031_13_gram0

theorem box27031_13_checked : box27031_13.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27031_13_gram0)
    box27031_13_start_eq box27031_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

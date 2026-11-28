module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram244
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram317
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram385
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.box27034_13_gram444

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_13_gram5 : Tree 12 := .split 0 0x0 4 6 (-118321138968951) box27034_13_gram6 box27034_13_gram85
private theorem box27034_13_gram5_checked : box27034_13_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram5_run box27034_13_gram5_left_eq box27034_13_gram5_right_eq box27034_13_gram6_checked box27034_13_gram85_checked

def box27034_13_gram1 : Tree 12 := .split 0 0x0 0 11 (-70458525772864) box27034_13_gram2 box27034_13_gram5
private theorem box27034_13_gram1_checked : box27034_13_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram1_run box27034_13_gram1_left_eq box27034_13_gram1_right_eq box27034_13_gram2_checked box27034_13_gram5_checked

def box27034_13_gram243 : Tree 12 := .split 1 0x6120 4 6 (-118321138968951) box27034_13_gram244 box27034_13_gram317
private theorem box27034_13_gram243_checked : box27034_13_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram141_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram243_run box27034_13_gram243_left_eq box27034_13_gram243_right_eq box27034_13_gram244_checked box27034_13_gram317_checked

def box27034_13_gram141 : Tree 12 := .split 0 0x0 0 6 (118321138968950) box27034_13_gram142 box27034_13_gram243
private theorem box27034_13_gram141_checked : box27034_13_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram141_run box27034_13_gram141_left_eq box27034_13_gram141_right_eq box27034_13_gram142_checked box27034_13_gram243_checked

def box27034_13_gram384 : Tree 12 := .split 0 0x0 0 6 (118321138968950) box27034_13_gram385 box27034_13_gram444
private theorem box27034_13_gram384_checked : box27034_13_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram384_run box27034_13_gram384_left_eq box27034_13_gram384_right_eq box27034_13_gram385_checked box27034_13_gram444_checked

def box27034_13_gram140 : Tree 12 := .split 0 0x0 0 11 (115820481966094) box27034_13_gram141 box27034_13_gram384
private theorem box27034_13_gram140_checked : box27034_13_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram140_run box27034_13_gram140_left_eq box27034_13_gram140_right_eq box27034_13_gram141_checked box27034_13_gram384_checked

def box27034_13_gram0 : Tree 12 := .split 9 0x42103210213032102130321021303210b051 0 11 (22680978096615) box27034_13_gram1 box27034_13_gram140
private theorem box27034_13_gram0_checked : box27034_13_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_start = true :=
  Tree.checkToFrom_split_eq box27034_13_gram0_run box27034_13_gram0_left_eq box27034_13_gram0_right_eq box27034_13_gram1_checked box27034_13_gram140_checked

def box27034_13 : CoherenceTree 12 := .box box27034_13_gram0

theorem box27034_13_checked : box27034_13.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27034_13_gram0)
    box27034_13_start_eq box27034_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

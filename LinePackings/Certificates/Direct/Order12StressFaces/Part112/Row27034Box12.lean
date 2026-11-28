module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram319
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram387
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.box27034_12_gram450

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_12_gram5 : Tree 12 := .split 0 0x0 4 6 (-117589355706549) box27034_12_gram6 box27034_12_gram89
private theorem box27034_12_gram5_checked : box27034_12_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram5_run box27034_12_gram5_left_eq box27034_12_gram5_right_eq box27034_12_gram6_checked box27034_12_gram89_checked

def box27034_12_gram1 : Tree 12 := .split 0 0x0 0 11 (-71475744051561) box27034_12_gram2 box27034_12_gram5
private theorem box27034_12_gram1_checked : box27034_12_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram1_run box27034_12_gram1_left_eq box27034_12_gram1_right_eq box27034_12_gram2_checked box27034_12_gram5_checked

def box27034_12_gram237 : Tree 12 := .split 1 0x6120 4 6 (-117589355706549) box27034_12_gram238 box27034_12_gram319
private theorem box27034_12_gram237_checked : box27034_12_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram145_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram237_run box27034_12_gram237_left_eq box27034_12_gram237_right_eq box27034_12_gram238_checked box27034_12_gram319_checked

def box27034_12_gram145 : Tree 12 := .split 0 0x0 0 6 (117589355706549) box27034_12_gram146 box27034_12_gram237
private theorem box27034_12_gram145_checked : box27034_12_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram145_run box27034_12_gram145_left_eq box27034_12_gram145_right_eq box27034_12_gram146_checked box27034_12_gram237_checked

def box27034_12_gram386 : Tree 12 := .split 0 0x0 0 6 (117589355706549) box27034_12_gram387 box27034_12_gram450
private theorem box27034_12_gram386_checked : box27034_12_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram144_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram386_run box27034_12_gram386_left_eq box27034_12_gram386_right_eq box27034_12_gram387_checked box27034_12_gram450_checked

def box27034_12_gram144 : Tree 12 := .split 0 0x0 0 11 (115235118601906) box27034_12_gram145 box27034_12_gram386
private theorem box27034_12_gram144_checked : box27034_12_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram144_run box27034_12_gram144_left_eq box27034_12_gram144_right_eq box27034_12_gram145_checked box27034_12_gram386_checked

def box27034_12_gram0 : Tree 12 := .split 7 0x421032102130321021303210b051 0 11 (21879687275173) box27034_12_gram1 box27034_12_gram144
private theorem box27034_12_gram0_checked : box27034_12_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_start = true :=
  Tree.checkToFrom_split_eq box27034_12_gram0_run box27034_12_gram0_left_eq box27034_12_gram0_right_eq box27034_12_gram1_checked box27034_12_gram144_checked

def box27034_12 : CoherenceTree 12 := .box box27034_12_gram0

theorem box27034_12_checked : box27034_12.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27034_12_gram0)
    box27034_12_start_eq box27034_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

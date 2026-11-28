module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.box27696_11_gram46

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_11_gram22 : Tree 12 := .split 0 0x0 7 11 (-89385585287854) box27696_11_gram23 box27696_11_gram34
private theorem box27696_11_gram22_checked : box27696_11_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram22_run box27696_11_gram22_left_eq box27696_11_gram22_right_eq box27696_11_gram23_checked box27696_11_gram34_checked

def box27696_11_gram10 : Tree 12 := .split 2 0xa8b7b397 6 7 (61820651595397) box27696_11_gram11 box27696_11_gram22
private theorem box27696_11_gram10_checked : box27696_11_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram10_run box27696_11_gram10_left_eq box27696_11_gram10_right_eq box27696_11_gram11_checked box27696_11_gram22_checked

def box27696_11_gram9 : Tree 12 := .split 1 0x7386 7 11 (-68453110686722) box27696_11_gram10 box27696_11_gram45
private theorem box27696_11_gram9_checked : box27696_11_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram9_run box27696_11_gram9_left_eq box27696_11_gram9_right_eq box27696_11_gram10_checked box27696_11_gram45_checked

def box27696_11_gram8 : Tree 12 := .split 0 0x0 6 7 (97053141706336) box27696_11_gram9 box27696_11_gram46
private theorem box27696_11_gram8_checked : box27696_11_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram8_run box27696_11_gram8_left_eq box27696_11_gram8_right_eq box27696_11_gram9_checked box27696_11_gram46_checked

def box27696_11_gram0 : Tree 12 := .split 6 0xa6957395b184618385638531 7 11 (-110318059888985) box27696_11_gram1 box27696_11_gram8
private theorem box27696_11_gram0_checked : box27696_11_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_start = true :=
  Tree.checkToFrom_split_eq box27696_11_gram0_run box27696_11_gram0_left_eq box27696_11_gram0_right_eq box27696_11_gram1_checked box27696_11_gram8_checked

def box27696_11 : CoherenceTree 12 := .box box27696_11_gram0

theorem box27696_11_checked : box27696_11.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27696_11_gram0)
    box27696_11_start_eq box27696_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

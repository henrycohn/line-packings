module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.box27696_12_gram68

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27696_12_gram31 : Tree 12 := .split 3 0x214042b7b397 6 7 (79262193222307) box27696_12_gram32 box27696_12_gram43
private theorem box27696_12_gram31_checked : box27696_12_gram31.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram31_run box27696_12_gram31_left_eq box27696_12_gram31_right_eq box27696_12_gram32_checked box27696_12_gram43_checked

def box27696_12_gram30 : Tree 12 := .split 0 0x0 7 11 (-89179219614370) box27696_12_gram31 box27696_12_gram52
private theorem box27696_12_gram30_checked : box27696_12_gram30.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram30_run box27696_12_gram30_left_eq box27696_12_gram30_right_eq box27696_12_gram31_checked box27696_12_gram52_checked

def box27696_12_gram12 : Tree 12 := .split 1 0xa8b7 6 7 (62068892848981) box27696_12_gram13 box27696_12_gram30
private theorem box27696_12_gram12_checked : box27696_12_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram12_run box27696_12_gram12_left_eq box27696_12_gram12_right_eq box27696_12_gram13_checked box27696_12_gram30_checked

def box27696_12_gram11 : Tree 12 := .split 0 0x0 7 11 (-68680243777023) box27696_12_gram12 box27696_12_gram67
private theorem box27696_12_gram11_checked : box27696_12_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram11_run box27696_12_gram11_left_eq box27696_12_gram11_right_eq box27696_12_gram12_checked box27696_12_gram67_checked

def box27696_12_gram10 : Tree 12 := .split 0 0x0 6 7 (96455493595634) box27696_12_gram11 box27696_12_gram68
private theorem box27696_12_gram10_checked : box27696_12_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram10_run box27696_12_gram10_left_eq box27696_12_gram10_right_eq box27696_12_gram11_checked box27696_12_gram68_checked

def box27696_12_gram0 : Tree 12 := .split 6 0xa6957395b184618385638531 7 11 (-109678195451717) box27696_12_gram1 box27696_12_gram10
private theorem box27696_12_gram0_checked : box27696_12_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_start = true :=
  Tree.checkToFrom_split_eq box27696_12_gram0_run box27696_12_gram0_left_eq box27696_12_gram0_right_eq box27696_12_gram1_checked box27696_12_gram10_checked

def box27696_12 : CoherenceTree 12 := .box box27696_12_gram0

theorem box27696_12_checked : box27696_12.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27696_12_gram0)
    box27696_12_start_eq box27696_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

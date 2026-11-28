module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.box12134_5_gram192

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_5_gram43 : Tree 12 := .split 0 0x0 9 10 (112494026408898) box12134_5_gram44 box12134_5_gram73
private theorem box12134_5_gram43_checked : box12134_5_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram43_run box12134_5_gram43_left_eq box12134_5_gram43_right_eq box12134_5_gram44_checked box12134_5_gram73_checked

def box12134_5_gram1 : Tree 12 := .split 1 0xb398 3 10 (-112494026408898) box12134_5_gram2 box12134_5_gram43
private theorem box12134_5_gram1_checked : box12134_5_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram1_run box12134_5_gram1_left_eq box12134_5_gram1_right_eq box12134_5_gram2_checked box12134_5_gram43_checked

def box12134_5_gram138 : Tree 12 := .split 0 0x0 9 10 (112494026408898) box12134_5_gram139 box12134_5_gram192
private theorem box12134_5_gram138_checked : box12134_5_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram138_run box12134_5_gram138_left_eq box12134_5_gram138_right_eq box12134_5_gram139_checked box12134_5_gram192_checked

def box12134_5_gram106 : Tree 12 := .split 1 0x5398 3 10 (-112494026408898) box12134_5_gram107 box12134_5_gram138
private theorem box12134_5_gram106_checked : box12134_5_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram106_run box12134_5_gram106_left_eq box12134_5_gram106_right_eq box12134_5_gram107_checked box12134_5_gram138_checked

def box12134_5_gram0 : Tree 12 := .split 8 0x3210213032102130321095b892b5b765 3 9 (112494026408898) box12134_5_gram1 box12134_5_gram106
private theorem box12134_5_gram0_checked : box12134_5_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_start = true :=
  Tree.checkToFrom_split_eq box12134_5_gram0_run box12134_5_gram0_left_eq box12134_5_gram0_right_eq box12134_5_gram1_checked box12134_5_gram106_checked

def box12134_5 : CoherenceTree 12 := .box box12134_5_gram0

theorem box12134_5_checked : box12134_5.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12134_5_gram0)
    box12134_5_start_eq box12134_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

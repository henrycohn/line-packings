module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.box12134_7_gram204

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_7_gram43 : Tree 12 := .split 0 0x0 9 10 (113944985933378) box12134_7_gram44 box12134_7_gram73
private theorem box12134_7_gram43_checked : box12134_7_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram43_run box12134_7_gram43_left_eq box12134_7_gram43_right_eq box12134_7_gram44_checked box12134_7_gram73_checked

def box12134_7_gram1 : Tree 12 := .split 0 0x0 3 10 (-113944985933378) box12134_7_gram2 box12134_7_gram43
private theorem box12134_7_gram1_checked : box12134_7_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram1_run box12134_7_gram1_left_eq box12134_7_gram1_right_eq box12134_7_gram2_checked box12134_7_gram43_checked

def box12134_7_gram138 : Tree 12 := .split 0 0x0 9 10 (113944985933378) box12134_7_gram139 box12134_7_gram204
private theorem box12134_7_gram138_checked : box12134_7_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram106_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram138_run box12134_7_gram138_left_eq box12134_7_gram138_right_eq box12134_7_gram139_checked box12134_7_gram204_checked

def box12134_7_gram106 : Tree 12 := .split 1 0x5398 3 10 (-113944985933378) box12134_7_gram107 box12134_7_gram138
private theorem box12134_7_gram106_checked : box12134_7_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram106_run box12134_7_gram106_left_eq box12134_7_gram106_right_eq box12134_7_gram107_checked box12134_7_gram138_checked

def box12134_7_gram0 : Tree 12 := .split 9 0x321021303210213032102130321092b5b765 3 9 (113944985933378) box12134_7_gram1 box12134_7_gram106
private theorem box12134_7_gram0_checked : box12134_7_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_start = true :=
  Tree.checkToFrom_split_eq box12134_7_gram0_run box12134_7_gram0_left_eq box12134_7_gram0_right_eq box12134_7_gram1_checked box12134_7_gram106_checked

def box12134_7 : CoherenceTree 12 := .box box12134_7_gram0

theorem box12134_7_checked : box12134_7.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12134_7_gram0)
    box12134_7_start_eq box12134_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

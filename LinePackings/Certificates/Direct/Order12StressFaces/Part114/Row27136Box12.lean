module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.box27136_12_gram106

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_12_gram36 : Tree 12 := .split 2 0x64977194 3 7 (141863825270063) box27136_12_gram37 box27136_12_gram66
private theorem box27136_12_gram36_checked : box27136_12_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram36_run box27136_12_gram36_left_eq box27136_12_gram36_right_eq box27136_12_gram37_checked box27136_12_gram66_checked

def box27136_12_gram69 : Tree 12 := .split 0 0x0 3 7 (141863825270063) box27136_12_gram70 box27136_12_gram81
private theorem box27136_12_gram69_checked : box27136_12_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram69_run box27136_12_gram69_left_eq box27136_12_gram69_right_eq box27136_12_gram70_checked box27136_12_gram81_checked

def box27136_12_gram35 : Tree 12 := .split 0 0x0 4 7 (-54598642109429) box27136_12_gram36 box27136_12_gram69
private theorem box27136_12_gram35_checked : box27136_12_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram35_run box27136_12_gram35_left_eq box27136_12_gram35_right_eq box27136_12_gram36_checked box27136_12_gram69_checked

def box27136_12_gram34 : Tree 12 := .split 0 0x0 3 7 (164106066822922) box27136_12_gram35 box27136_12_gram106
private theorem box27136_12_gram34_checked : box27136_12_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram34_run box27136_12_gram34_left_eq box27136_12_gram34_right_eq box27136_12_gram35_checked box27136_12_gram106_checked

def box27136_12_gram32 : Tree 12 := .split 0 0x0 4 7 (-82609122734400) box27136_12_gram33 box27136_12_gram34
private theorem box27136_12_gram32_checked : box27136_12_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram32_run box27136_12_gram32_left_eq box27136_12_gram32_right_eq box27136_12_gram33_checked box27136_12_gram34_checked

def box27136_12_gram0 : Tree 12 := .split 12 0x21303210927676922130321092764297719454a3a0439041 3 7 (119621583717204) box27136_12_gram1 box27136_12_gram32
private theorem box27136_12_gram0_checked : box27136_12_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_start = true :=
  Tree.checkToFrom_split_eq box27136_12_gram0_run box27136_12_gram0_left_eq box27136_12_gram0_right_eq box27136_12_gram1_checked box27136_12_gram32_checked

def box27136_12 : CoherenceTree 12 := .box box27136_12_gram0

theorem box27136_12_checked : box27136_12.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27136_12_gram0)
    box27136_12_start_eq box27136_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

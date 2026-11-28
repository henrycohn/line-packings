module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.box27679_1_gram112

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_1_gram13 : Tree 12 := .split 0 0x0 3 4 (163772071847990) box27679_1_gram14 box27679_1_gram31
private theorem box27679_1_gram13_checked : box27679_1_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram13_run box27679_1_gram13_left_eq box27679_1_gram13_right_eq box27679_1_gram14_checked box27679_1_gram31_checked

def box27679_1_gram11 : Tree 12 := .split 2 0xb3847341 1 7 (-145370398464542) box27679_1_gram12 box27679_1_gram13
private theorem box27679_1_gram11_checked : box27679_1_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram11_run box27679_1_gram11_left_eq box27679_1_gram11_right_eq box27679_1_gram12_checked box27679_1_gram13_checked

def box27679_1_gram1 : Tree 12 := .split 2 0x91748271 3 4 (123017388743602) box27679_1_gram2 box27679_1_gram11
private theorem box27679_1_gram1_checked : box27679_1_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram1_run box27679_1_gram1_left_eq box27679_1_gram1_right_eq box27679_1_gram2_checked box27679_1_gram11_checked

def box27679_1_gram63 : Tree 12 := .split 0 0x0 3 4 (163772071847990) box27679_1_gram64 box27679_1_gram95
private theorem box27679_1_gram63_checked : box27679_1_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram63_run box27679_1_gram63_left_eq box27679_1_gram63_right_eq box27679_1_gram64_checked box27679_1_gram95_checked

def box27679_1_gram62 : Tree 12 := .split 2 0x9140b384 1 7 (-58243955641274) box27679_1_gram63 box27679_1_gram112
private theorem box27679_1_gram62_checked : box27679_1_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram62_run box27679_1_gram62_left_eq box27679_1_gram62_right_eq box27679_1_gram63_checked box27679_1_gram112_checked

def box27679_1_gram44 : Tree 12 := .split 0 0x0 3 4 (123017388743602) box27679_1_gram45 box27679_1_gram62
private theorem box27679_1_gram44_checked : box27679_1_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram44_run box27679_1_gram44_left_eq box27679_1_gram44_right_eq box27679_1_gram45_checked box27679_1_gram62_checked

def box27679_1_gram0 : Tree 12 := .split 8 0x3210b184756371638531439021303210 1 7 (-101807177052908) box27679_1_gram1 box27679_1_gram44
private theorem box27679_1_gram0_checked : box27679_1_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_start = true :=
  Tree.checkToFrom_split_eq box27679_1_gram0_run box27679_1_gram0_left_eq box27679_1_gram0_right_eq box27679_1_gram1_checked box27679_1_gram44_checked

def box27679_1 : CoherenceTree 12 := .box box27679_1_gram0

theorem box27679_1_checked : box27679_1.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27679_1_gram0)
    box27679_1_start_eq box27679_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

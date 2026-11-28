module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.box22839_11_gram82

/-! # Gram checks for row 22839 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_11_gram11 : Tree 12 := .split 0 0x0 0 5 (171973061526451) box22839_11_gram12 box22839_11_gram13
private theorem box22839_11_gram11_checked : box22839_11_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram11_run box22839_11_gram11_left_eq box22839_11_gram11_right_eq box22839_11_gram12_checked box22839_11_gram13_checked

def box22839_11_gram1 : Tree 12 := .split 16 0x213032102153213032102153213032102153213032102153a743435195413210 4 5 (72733187333311) box22839_11_gram2 box22839_11_gram11
private theorem box22839_11_gram1_checked : box22839_11_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram1_run box22839_11_gram1_left_eq box22839_11_gram1_right_eq box22839_11_gram2_checked box22839_11_gram11_checked

def box22839_11_gram45 : Tree 12 := .split 2 0x40519541 0 5 (171973061526451) box22839_11_gram46 box22839_11_gram49
private theorem box22839_11_gram45_checked : box22839_11_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram45_run box22839_11_gram45_left_eq box22839_11_gram45_right_eq box22839_11_gram46_checked box22839_11_gram49_checked

def box22839_11_gram44 : Tree 12 := .split 17 0x21303210548721538430213032104375215375324390213032102153213032102153 4 5 (155610097269169) box22839_11_gram45 box22839_11_gram82
private theorem box22839_11_gram44_checked : box22839_11_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram44_run box22839_11_gram44_left_eq box22839_11_gram44_right_eq box22839_11_gram45_checked box22839_11_gram82_checked

def box22839_11_gram0 : Tree 12 := .split 15 0x80515031502164902130321064a9b3a92153857153717351853121303210 4 5 (115842285743861) box22839_11_gram1 box22839_11_gram44
private theorem box22839_11_gram0_checked : box22839_11_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_start = true :=
  Tree.checkToFrom_split_eq box22839_11_gram0_run box22839_11_gram0_left_eq box22839_11_gram0_right_eq box22839_11_gram1_checked box22839_11_gram44_checked

def box22839_11 : CoherenceTree 12 := .box box22839_11_gram0

theorem box22839_11_checked : box22839_11.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22839_11_gram0)
    box22839_11_start_eq box22839_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

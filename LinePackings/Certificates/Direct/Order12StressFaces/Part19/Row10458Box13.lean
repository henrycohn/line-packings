module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.box10458_13_gram68

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10458_13_gram18 : Tree 12 := .split 6 0x213032708740814370434031 3 9 (-109499246756313) box10458_13_gram19 box10458_13_gram40
private theorem box10458_13_gram18_checked : box10458_13_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram18_run box10458_13_gram18_left_eq box10458_13_gram18_right_eq box10458_13_gram19_checked box10458_13_gram40_checked

def box10458_13_gram12 : Tree 12 := .split 0 0x0 3 4 (77154862751901) box10458_13_gram13 box10458_13_gram18
private theorem box10458_13_gram12_checked : box10458_13_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram12_run box10458_13_gram12_left_eq box10458_13_gram12_right_eq box10458_13_gram13_checked box10458_13_gram18_checked

def box10458_13_gram11 : Tree 12 := .split 3 0x904143804031 3 9 (-89459324577688) box10458_13_gram12 box10458_13_gram63
private theorem box10458_13_gram11_checked : box10458_13_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram11_run box10458_13_gram11_left_eq box10458_13_gram11_right_eq box10458_13_gram12_checked box10458_13_gram63_checked

def box10458_13_gram10 : Tree 12 := .split 15 0x403143804310403143804310403143804310403143802130431040314380 3 4 (101006907788480) box10458_13_gram11 box10458_13_gram68
private theorem box10458_13_gram10_checked : box10458_13_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram10_run box10458_13_gram10_left_eq box10458_13_gram10_right_eq box10458_13_gram11_checked box10458_13_gram68_checked

def box10458_13_gram0 : Tree 12 := .split 5 0x86bab4a8937263729271 3 9 (-129539168934938) box10458_13_gram1 box10458_13_gram10
private theorem box10458_13_gram0_checked : box10458_13_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_start = true :=
  Tree.checkToFrom_split_eq box10458_13_gram0_run box10458_13_gram0_left_eq box10458_13_gram0_right_eq box10458_13_gram1_checked box10458_13_gram10_checked

def box10458_13 : CoherenceTree 12 := .box box10458_13_gram0

theorem box10458_13_checked : box10458_13.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10458_13_gram0)
    box10458_13_start_eq box10458_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

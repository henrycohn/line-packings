module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.box10458_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.box10458_12_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.box10458_12_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.box10458_12_gram52

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box10458_12_gram11 : Tree 12 := .split 5 0x9041403143804031a384 3 9 (-87456498500359) box10458_12_gram12 box10458_12_gram49
private theorem box10458_12_gram11_checked : box10458_12_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram11_run box10458_12_gram11_left_eq box10458_12_gram11_right_eq box10458_12_gram12_checked box10458_12_gram49_checked

def box10458_12_gram10 : Tree 12 := .split 23 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 3 4 (100065295037780) box10458_12_gram11 box10458_12_gram52
private theorem box10458_12_gram10_checked : box10458_12_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram10_run box10458_12_gram10_left_eq box10458_12_gram10_right_eq box10458_12_gram11_checked box10458_12_gram52_checked

def box10458_12_gram0 : Tree 12 := .split 6 0x86bab4a842979276a7926372 3 9 (-128080806247741) box10458_12_gram1 box10458_12_gram10
private theorem box10458_12_gram0_checked : box10458_12_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_start = true :=
  Tree.checkToFrom_split_eq box10458_12_gram0_run box10458_12_gram0_left_eq box10458_12_gram0_right_eq box10458_12_gram1_checked box10458_12_gram10_checked

def box10458_12 : CoherenceTree 12 := .box box10458_12_gram0

theorem box10458_12_checked : box10458_12.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10458_12_gram0)
    box10458_12_start_eq box10458_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

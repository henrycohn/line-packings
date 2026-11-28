module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.box21109_11_gram50

/-! # Gram checks for row 21109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_11_gram5 : Tree 12 := .split 10 0x5410738521538043532150213210845321535321 0 7 (176110153874579) box21109_11_gram6 box21109_11_gram19
private theorem box21109_11_gram5_checked : box21109_11_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram5_run box21109_11_gram5_left_eq box21109_11_gram5_right_eq box21109_11_gram6_checked box21109_11_gram19_checked

def box21109_11_gram42 : Tree 12 := .split 0 0x0 0 7 (192719787808542) box21109_11_gram43 box21109_11_gram50
private theorem box21109_11_gram42_checked : box21109_11_gram42.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram42_run box21109_11_gram42_left_eq box21109_11_gram42_right_eq box21109_11_gram43_checked box21109_11_gram50_checked

def box21109_11_gram36 : Tree 12 := .split 12 0x654021303210213054104210321050212130321021303210 0 7 (176110153874579) box21109_11_gram37 box21109_11_gram42
private theorem box21109_11_gram36_checked : box21109_11_gram36.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram36_run box21109_11_gram36_left_eq box21109_11_gram36_right_eq box21109_11_gram37_checked box21109_11_gram42_checked

def box21109_11_gram4 : Tree 12 := .split 0 0x0 1 2 (87413832808190) box21109_11_gram5 box21109_11_gram36
private theorem box21109_11_gram4_checked : box21109_11_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_11_gram4_run box21109_11_gram4_left_eq box21109_11_gram4_right_eq box21109_11_gram5_checked box21109_11_gram36_checked

def box21109_11_gram0 : Tree 12 := .split 24 0x5481804184535481541050212130321054322130321098b7748573857185847542532153904332606340213063103210 0 7 (142890886006653) box21109_11_gram1 box21109_11_gram4
private theorem box21109_11_gram0_checked : box21109_11_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_start = true :=
  Tree.checkToFrom_split_eq box21109_11_gram0_run box21109_11_gram0_left_eq box21109_11_gram0_right_eq box21109_11_gram1_checked box21109_11_gram4_checked

def box21109_11 : CoherenceTree 12 := .box box21109_11_gram0

theorem box21109_11_checked : box21109_11.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21109_11_gram0)
    box21109_11_start_eq box21109_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.box11439_15_gram84

/-! # Gram checks for row 11439 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_15_gram5 : Tree 12 := .split 0 0x0 3 5 (-72133708194380) box11439_15_gram6 box11439_15_gram23
private theorem box11439_15_gram5_checked : box11439_15_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram5_run box11439_15_gram5_left_eq box11439_15_gram5_right_eq box11439_15_gram6_checked box11439_15_gram23_checked

def box11439_15_gram34 : Tree 12 := .split 0 0x0 3 5 (-72133708194380) box11439_15_gram35 box11439_15_gram48
private theorem box11439_15_gram34_checked : box11439_15_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram34_run box11439_15_gram34_left_eq box11439_15_gram34_right_eq box11439_15_gram35_checked box11439_15_gram48_checked

def box11439_15_gram4 : Tree 12 := .split 0 0x0 3 10 (-164743236225480) box11439_15_gram5 box11439_15_gram34
private theorem box11439_15_gram4_checked : box11439_15_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram4_run box11439_15_gram4_left_eq box11439_15_gram4_right_eq box11439_15_gram5_checked box11439_15_gram34_checked

def box11439_15_gram3 : Tree 12 := .split 0 0x0 0 5 (113967486704656) box11439_15_gram4 box11439_15_gram63
private theorem box11439_15_gram3_checked : box11439_15_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram3_run box11439_15_gram3_left_eq box11439_15_gram3_right_eq box11439_15_gram4_checked box11439_15_gram63_checked

def box11439_15_gram1 : Tree 12 := .split 0 0x0 3 5 (-114391044435157) box11439_15_gram2 box11439_15_gram3
private theorem box11439_15_gram1_checked : box11439_15_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram1_run box11439_15_gram1_left_eq box11439_15_gram1_right_eq box11439_15_gram2_checked box11439_15_gram3_checked

def box11439_15_gram0 : Tree 12 := .split 8 0x2130403132704253b372637250724371 3 10 (-119787614801521) box11439_15_gram1 box11439_15_gram84
private theorem box11439_15_gram0_checked : box11439_15_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_start = true :=
  Tree.checkToFrom_split_eq box11439_15_gram0_run box11439_15_gram0_left_eq box11439_15_gram0_right_eq box11439_15_gram1_checked box11439_15_gram84_checked

def box11439_15 : CoherenceTree 12 := .box box11439_15_gram0

theorem box11439_15_checked : box11439_15.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11439_15_gram0)
    box11439_15_start_eq box11439_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

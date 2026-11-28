module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.box27773_10_gram80

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_10_gram6 : Tree 12 := .split 0 0x0 1 2 (56778060745488) box27773_10_gram7 box27773_10_gram16
private theorem box27773_10_gram6_checked : box27773_10_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram6_run box27773_10_gram6_left_eq box27773_10_gram6_right_eq box27773_10_gram7_checked box27773_10_gram16_checked

def box27773_10_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (73411554828950) box27773_10_gram3 box27773_10_gram6
private theorem box27773_10_gram2_checked : box27773_10_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram2_run box27773_10_gram2_left_eq box27773_10_gram2_right_eq box27773_10_gram3_checked box27773_10_gram6_checked

def box27773_10_gram1 : Tree 12 := .split 0 0x0 1 2 (89150402626726) box27773_10_gram2 box27773_10_gram37
private theorem box27773_10_gram1_checked : box27773_10_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram1_run box27773_10_gram1_left_eq box27773_10_gram1_right_eq box27773_10_gram2_checked box27773_10_gram37_checked

def box27773_10_gram50 : Tree 12 := .split 1 0x4051 1 2 (56778060745488) box27773_10_gram51 box27773_10_gram64
private theorem box27773_10_gram50_checked : box27773_10_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram50_run box27773_10_gram50_left_eq box27773_10_gram50_right_eq box27773_10_gram51_checked box27773_10_gram64_checked

def box27773_10_gram49 : Tree 12 := .split 2 0xa2878271 0 5 (163038303686166) box27773_10_gram50 box27773_10_gram75
private theorem box27773_10_gram49_checked : box27773_10_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram49_run box27773_10_gram49_left_eq box27773_10_gram49_right_eq box27773_10_gram50_checked box27773_10_gram75_checked

def box27773_10_gram48 : Tree 12 := .split 0 0x0 1 2 (89150402626726) box27773_10_gram49 box27773_10_gram80
private theorem box27773_10_gram48_checked : box27773_10_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram48_run box27773_10_gram48_left_eq box27773_10_gram48_right_eq box27773_10_gram49_checked box27773_10_gram80_checked

def box27773_10_gram0 : Tree 12 := .split 7 0x21303210a6b4b764b2649254a781 0 5 (118224929257558) box27773_10_gram1 box27773_10_gram48
private theorem box27773_10_gram0_checked : box27773_10_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_start = true :=
  Tree.checkToFrom_split_eq box27773_10_gram0_run box27773_10_gram0_left_eq box27773_10_gram0_right_eq box27773_10_gram1_checked box27773_10_gram48_checked

def box27773_10 : CoherenceTree 12 := .box box27773_10_gram0

theorem box27773_10_checked : box27773_10.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27773_10_gram0)
    box27773_10_start_eq box27773_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

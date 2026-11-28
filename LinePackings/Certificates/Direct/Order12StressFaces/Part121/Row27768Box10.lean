module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.box27768_10_gram88

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_10_gram8 : Tree 12 := .split 0 0x0 1 2 (56778060745488) box27768_10_gram9 box27768_10_gram18
private theorem box27768_10_gram8_checked : box27768_10_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram8_run box27768_10_gram8_left_eq box27768_10_gram8_right_eq box27768_10_gram9_checked box27768_10_gram18_checked

def box27768_10_gram2 : Tree 12 := .split 0 0x0 0 5 (73411554828950) box27768_10_gram3 box27768_10_gram8
private theorem box27768_10_gram2_checked : box27768_10_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram2_run box27768_10_gram2_left_eq box27768_10_gram2_right_eq box27768_10_gram3_checked box27768_10_gram8_checked

def box27768_10_gram1 : Tree 12 := .split 0 0x0 1 2 (89150402626726) box27768_10_gram2 box27768_10_gram39
private theorem box27768_10_gram1_checked : box27768_10_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram1_run box27768_10_gram1_left_eq box27768_10_gram1_right_eq box27768_10_gram2_checked box27768_10_gram39_checked

def box27768_10_gram54 : Tree 12 := .split 1 0x4051 1 2 (56778060745488) box27768_10_gram55 box27768_10_gram70
private theorem box27768_10_gram54_checked : box27768_10_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram54_run box27768_10_gram54_left_eq box27768_10_gram54_right_eq box27768_10_gram55_checked box27768_10_gram70_checked

def box27768_10_gram53 : Tree 12 := .split 0 0x0 0 5 (163038303686166) box27768_10_gram54 box27768_10_gram83
private theorem box27768_10_gram53_checked : box27768_10_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram53_run box27768_10_gram53_left_eq box27768_10_gram53_right_eq box27768_10_gram54_checked box27768_10_gram83_checked

def box27768_10_gram52 : Tree 12 := .split 0 0x0 1 2 (89150402626726) box27768_10_gram53 box27768_10_gram88
private theorem box27768_10_gram52_checked : box27768_10_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram52_run box27768_10_gram52_left_eq box27768_10_gram52_right_eq box27768_10_gram53_checked box27768_10_gram88_checked

def box27768_10_gram0 : Tree 12 := .split 7 0x2130321087a175a1924021303210 0 5 (118224929257558) box27768_10_gram1 box27768_10_gram52
private theorem box27768_10_gram0_checked : box27768_10_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_start = true :=
  Tree.checkToFrom_split_eq box27768_10_gram0_run box27768_10_gram0_left_eq box27768_10_gram0_right_eq box27768_10_gram1_checked box27768_10_gram52_checked

def box27768_10 : CoherenceTree 12 := .box box27768_10_gram0

theorem box27768_10_checked : box27768_10.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27768_10_gram0)
    box27768_10_start_eq box27768_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

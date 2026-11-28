module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.box27768_14_gram112

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_14_gram24 : Tree 12 := .split 1 0x3210 0 5 (98946982422611) box27768_14_gram25 box27768_14_gram38
private theorem box27768_14_gram24_checked : box27768_14_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram24_run box27768_14_gram24_left_eq box27768_14_gram24_right_eq box27768_14_gram25_checked box27768_14_gram38_checked

def box27768_14_gram10 : Tree 12 := .split 0 0x0 1 2 (60606597546663) box27768_14_gram11 box27768_14_gram24
private theorem box27768_14_gram10_checked : box27768_14_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram10_run box27768_14_gram10_left_eq box27768_14_gram10_right_eq box27768_14_gram11_checked box27768_14_gram24_checked

def box27768_14_gram2 : Tree 12 := .split 0 0x0 0 5 (76870494558632) box27768_14_gram3 box27768_14_gram10
private theorem box27768_14_gram2_checked : box27768_14_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram2_run box27768_14_gram2_left_eq box27768_14_gram2_right_eq box27768_14_gram3_checked box27768_14_gram10_checked

def box27768_14_gram53 : Tree 12 := .split 16 0x213032108231a321732121303210502121303210213032102130321021303210 0 5 (78681035791122) box27768_14_gram54 box27768_14_gram61
private theorem box27768_14_gram53_checked : box27768_14_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram53_run box27768_14_gram53_left_eq box27768_14_gram53_right_eq box27768_14_gram54_checked box27768_14_gram61_checked

def box27768_14_gram1 : Tree 12 := .split 0 0x0 1 2 (92434832834617) box27768_14_gram2 box27768_14_gram53
private theorem box27768_14_gram1_checked : box27768_14_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram1_run box27768_14_gram1_left_eq box27768_14_gram1_right_eq box27768_14_gram2_checked box27768_14_gram53_checked

def box27768_14_gram72 : Tree 12 := .split 4 0x73a27642a3213250 1 2 (44692479902686) box27768_14_gram73 box27768_14_gram80
private theorem box27768_14_gram72_checked : box27768_14_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram72_run box27768_14_gram72_left_eq box27768_14_gram72_right_eq box27768_14_gram73_checked box27768_14_gram80_checked

def box27768_14_gram71 : Tree 12 := .split 1 0xa271 0 5 (143099958150569) box27768_14_gram72 box27768_14_gram91
private theorem box27768_14_gram71_checked : box27768_14_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram71_run box27768_14_gram71_left_eq box27768_14_gram71_right_eq box27768_14_gram72_checked box27768_14_gram91_checked

def box27768_14_gram70 : Tree 12 := .split 2 0x43904051 1 2 (60606597546663) box27768_14_gram71 box27768_14_gram92
private theorem box27768_14_gram70_checked : box27768_14_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram70_run box27768_14_gram70_left_eq box27768_14_gram70_right_eq box27768_14_gram71_checked box27768_14_gram92_checked

def box27768_14_gram69 : Tree 12 := .split 0 0x0 0 5 (165176446014548) box27768_14_gram70 box27768_14_gram107
private theorem box27768_14_gram69_checked : box27768_14_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram69_run box27768_14_gram69_left_eq box27768_14_gram69_right_eq box27768_14_gram70_checked box27768_14_gram107_checked

def box27768_14_gram68 : Tree 12 := .split 0 0x0 1 2 (92434832834617) box27768_14_gram69 box27768_14_gram112
private theorem box27768_14_gram68_checked : box27768_14_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram68_run box27768_14_gram68_left_eq box27768_14_gram68_right_eq box27768_14_gram69_checked box27768_14_gram112_checked

def box27768_14_gram0 : Tree 12 := .split 7 0x21303210b264926475a121303210 0 5 (121023470286590) box27768_14_gram1 box27768_14_gram68
private theorem box27768_14_gram0_checked : box27768_14_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_start = true :=
  Tree.checkToFrom_split_eq box27768_14_gram0_run box27768_14_gram0_left_eq box27768_14_gram0_right_eq box27768_14_gram1_checked box27768_14_gram68_checked

def box27768_14 : CoherenceTree 12 := .box box27768_14_gram0

theorem box27768_14_checked : box27768_14.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27768_14_gram0)
    box27768_14_start_eq box27768_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

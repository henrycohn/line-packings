module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.box27768_15_gram128

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_15_gram26 : Tree 12 := .split 1 0x3210 0 5 (99733248854096) box27768_15_gram27 box27768_15_gram40
private theorem box27768_15_gram26_checked : box27768_15_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram26_run box27768_15_gram26_left_eq box27768_15_gram26_right_eq box27768_15_gram27_checked box27768_15_gram40_checked

def box27768_15_gram12 : Tree 12 := .split 0 0x0 1 2 (61567976695786) box27768_15_gram13 box27768_15_gram26
private theorem box27768_15_gram12_checked : box27768_15_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram12_run box27768_15_gram12_left_eq box27768_15_gram12_right_eq box27768_15_gram13_checked box27768_15_gram26_checked

def box27768_15_gram2 : Tree 12 := .split 0 0x0 0 5 (77740127095028) box27768_15_gram3 box27768_15_gram12
private theorem box27768_15_gram2_checked : box27768_15_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram2_run box27768_15_gram2_left_eq box27768_15_gram2_right_eq box27768_15_gram3_checked box27768_15_gram12_checked

def box27768_15_gram55 : Tree 12 := .split 15 0x213032102130632032105021213032108231213032102130321021303210 0 5 (79675564356622) box27768_15_gram56 box27768_15_gram67
private theorem box27768_15_gram55_checked : box27768_15_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram55_run box27768_15_gram55_left_eq box27768_15_gram55_right_eq box27768_15_gram56_checked box27768_15_gram67_checked

def box27768_15_gram1 : Tree 12 := .split 0 0x0 1 2 (93259581437970) box27768_15_gram2 box27768_15_gram55
private theorem box27768_15_gram1_checked : box27768_15_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram1_run box27768_15_gram1_left_eq box27768_15_gram1_right_eq box27768_15_gram2_checked box27768_15_gram55_checked

def box27768_15_gram79 : Tree 12 := .split 6 0xa021a08373a2a271a3213210 0 5 (132722931492699) box27768_15_gram80 box27768_15_gram81
private theorem box27768_15_gram79_checked : box27768_15_gram79.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram79_run box27768_15_gram79_left_eq box27768_15_gram79_right_eq box27768_15_gram80_checked box27768_15_gram81_checked

def box27768_15_gram78 : Tree 12 := .split 4 0x73a27642a3213250 1 2 (45722174324694) box27768_15_gram79 box27768_15_gram90
private theorem box27768_15_gram78_checked : box27768_15_gram78.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram78_run box27768_15_gram78_left_eq box27768_15_gram78_right_eq box27768_15_gram79_checked box27768_15_gram90_checked

def box27768_15_gram77 : Tree 12 := .split 1 0xa271 0 5 (143719492372233) box27768_15_gram78 box27768_15_gram105
private theorem box27768_15_gram77_checked : box27768_15_gram77.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram77_run box27768_15_gram77_left_eq box27768_15_gram77_right_eq box27768_15_gram78_checked box27768_15_gram105_checked

def box27768_15_gram76 : Tree 12 := .split 1 0x4051 1 2 (61567976695786) box27768_15_gram77 box27768_15_gram106
private theorem box27768_15_gram76_checked : box27768_15_gram76.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram76_run box27768_15_gram76_left_eq box27768_15_gram76_right_eq box27768_15_gram77_checked box27768_15_gram106_checked

def box27768_15_gram75 : Tree 12 := .split 0 0x0 0 5 (165712614131302) box27768_15_gram76 box27768_15_gram123
private theorem box27768_15_gram75_checked : box27768_15_gram75.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram75_run box27768_15_gram75_left_eq box27768_15_gram75_right_eq box27768_15_gram76_checked box27768_15_gram123_checked

def box27768_15_gram74 : Tree 12 := .split 0 0x0 1 2 (93259581437970) box27768_15_gram75 box27768_15_gram128
private theorem box27768_15_gram74_checked : box27768_15_gram74.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram74_run box27768_15_gram74_left_eq box27768_15_gram74_right_eq box27768_15_gram75_checked box27768_15_gram128_checked

def box27768_15_gram0 : Tree 12 := .split 7 0x21303210b26475a1924021303210 0 5 (121726370613165) box27768_15_gram1 box27768_15_gram74
private theorem box27768_15_gram0_checked : box27768_15_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_start = true :=
  Tree.checkToFrom_split_eq box27768_15_gram0_run box27768_15_gram0_left_eq box27768_15_gram0_right_eq box27768_15_gram1_checked box27768_15_gram74_checked

def box27768_15 : CoherenceTree 12 := .box box27768_15_gram0

theorem box27768_15_checked : box27768_15.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27768_15_gram0)
    box27768_15_start_eq box27768_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

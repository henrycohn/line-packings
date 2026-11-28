module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.box27658_11_gram192

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_11_gram16 : Tree 12 := .split 2 0xb3844371 0 7 (68072651503076) box27658_11_gram17 box27658_11_gram30
private theorem box27658_11_gram16_checked : box27658_11_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram16_run box27658_11_gram16_left_eq box27658_11_gram16_right_eq box27658_11_gram17_checked box27658_11_gram30_checked

def box27658_11_gram10 : Tree 12 := .split 1 0x8071 1 7 (-130099788582439) box27658_11_gram11 box27658_11_gram16
private theorem box27658_11_gram10_checked : box27658_11_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram10_run box27658_11_gram10_left_eq box27658_11_gram10_right_eq box27658_11_gram11_checked box27658_11_gram16_checked

def box27658_11_gram2 : Tree 12 := .split 2 0x95749740 0 7 (53880424470417) box27658_11_gram3 box27658_11_gram10
private theorem box27658_11_gram2_checked : box27658_11_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram2_run box27658_11_gram2_left_eq box27658_11_gram2_right_eq box27658_11_gram3_checked box27658_11_gram10_checked

def box27658_11_gram1 : Tree 12 := .split 9 0x974150217130a17591749173827173517041 0 7 (82264878535736) box27658_11_gram2 box27658_11_gram37
private theorem box27658_11_gram1_checked : box27658_11_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram1_run box27658_11_gram1_left_eq box27658_11_gram1_right_eq box27658_11_gram2_checked box27658_11_gram37_checked

def box27658_11_gram54 : Tree 12 := .split 0 0x0 1 7 (-103857954392577) box27658_11_gram55 box27658_11_gram74
private theorem box27658_11_gram54_checked : box27658_11_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram54_run box27658_11_gram54_left_eq box27658_11_gram54_right_eq box27658_11_gram55_checked box27658_11_gram74_checked

def box27658_11_gram53 : Tree 12 := .split 1 0x8071 0 7 (91592069920696) box27658_11_gram54 box27658_11_gram85
private theorem box27658_11_gram53_checked : box27658_11_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram53_run box27658_11_gram53_left_eq box27658_11_gram53_right_eq box27658_11_gram54_checked box27658_11_gram85_checked

def box27658_11_gram122 : Tree 12 := .split 1 0x8071 1 7 (-81468816110441) box27658_11_gram123 box27658_11_gram142
private theorem box27658_11_gram122_checked : box27658_11_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram122_run box27658_11_gram122_left_eq box27658_11_gram122_right_eq box27658_11_gram123_checked box27658_11_gram142_checked

def box27658_11_gram106 : Tree 12 := .split 1 0x5471 0 7 (91592069920696) box27658_11_gram107 box27658_11_gram122
private theorem box27658_11_gram106_checked : box27658_11_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram106_run box27658_11_gram106_left_eq box27658_11_gram106_right_eq box27658_11_gram107_checked box27658_11_gram122_checked

def box27658_11_gram52 : Tree 12 := .split 0 0x0 1 7 (-92663385251509) box27658_11_gram53 box27658_11_gram106
private theorem box27658_11_gram52_checked : box27658_11_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram52_run box27658_11_gram52_left_eq box27658_11_gram52_right_eq box27658_11_gram53_checked box27658_11_gram106_checked

def box27658_11_gram40 : Tree 12 := .split 0 0x0 0 7 (69560036748830) box27658_11_gram41 box27658_11_gram52
private theorem box27658_11_gram40_checked : box27658_11_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram40_run box27658_11_gram40_left_eq box27658_11_gram40_right_eq box27658_11_gram41_checked box27658_11_gram52_checked

def box27658_11_gram39 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27658_11_gram40 box27658_11_gram155
private theorem box27658_11_gram39_checked : box27658_11_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram39_run box27658_11_gram39_left_eq box27658_11_gram39_right_eq box27658_11_gram40_checked box27658_11_gram155_checked

def box27658_11_gram161 : Tree 12 := .split 2 0x43505071 0 7 (124527233472076) box27658_11_gram162 box27658_11_gram179
private theorem box27658_11_gram161_checked : box27658_11_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram161_run box27658_11_gram161_left_eq box27658_11_gram161_right_eq box27658_11_gram162_checked box27658_11_gram179_checked

def box27658_11_gram159 : Tree 12 := .split 2 0x43505071 1 7 (-88338372387496) box27658_11_gram160 box27658_11_gram161
private theorem box27658_11_gram159_checked : box27658_11_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram158_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram159_run box27658_11_gram159_left_eq box27658_11_gram159_right_eq box27658_11_gram160_checked box27658_11_gram161_checked

def box27658_11_gram158 : Tree 12 := .split 0 0x0 0 7 (135430363851591) box27658_11_gram159 box27658_11_gram190
private theorem box27658_11_gram158_checked : box27658_11_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram157_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram158_run box27658_11_gram158_left_eq box27658_11_gram158_right_eq box27658_11_gram159_checked box27658_11_gram190_checked

def box27658_11_gram157 : Tree 12 := .split 1 0x8071 0 7 (157236624610620) box27658_11_gram158 box27658_11_gram191
private theorem box27658_11_gram157_checked : box27658_11_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram156_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram157_run box27658_11_gram157_left_eq box27658_11_gram157_right_eq box27658_11_gram158_checked box27658_11_gram191_checked

def box27658_11_gram156 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27658_11_gram157 box27658_11_gram192
private theorem box27658_11_gram156_checked : box27658_11_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram156_run box27658_11_gram156_left_eq box27658_11_gram156_right_eq box27658_11_gram157_checked box27658_11_gram192_checked

def box27658_11_gram38 : Tree 12 := .split 0 0x0 0 7 (113624103092562) box27658_11_gram39 box27658_11_gram156
private theorem box27658_11_gram38_checked : box27658_11_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram38_run box27658_11_gram38_left_eq box27658_11_gram38_right_eq box27658_11_gram39_checked box27658_11_gram156_checked

def box27658_11_gram0 : Tree 12 := .split 4 0x9784b18476536152 1 7 (-115052523533645) box27658_11_gram1 box27658_11_gram38
private theorem box27658_11_gram0_checked : box27658_11_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_start = true :=
  Tree.checkToFrom_split_eq box27658_11_gram0_run box27658_11_gram0_left_eq box27658_11_gram0_right_eq box27658_11_gram1_checked box27658_11_gram38_checked

def box27658_11 : CoherenceTree 12 := .box box27658_11_gram0

theorem box27658_11_checked : box27658_11.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27658_11_gram0)
    box27658_11_start_eq box27658_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

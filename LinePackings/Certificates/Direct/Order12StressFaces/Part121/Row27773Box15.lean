module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.box27773_15_gram110

/-! # Gram checks for row 27773 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_15_gram24 : Tree 12 := .split 3 0x637276423210 0 5 (99733248854096) box27773_15_gram25 box27773_15_gram38
private theorem box27773_15_gram24_checked : box27773_15_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram24_run box27773_15_gram24_left_eq box27773_15_gram24_right_eq box27773_15_gram25_checked box27773_15_gram38_checked

def box27773_15_gram10 : Tree 12 := .split 0 0x0 1 2 (61567976695786) box27773_15_gram11 box27773_15_gram24
private theorem box27773_15_gram10_checked : box27773_15_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram10_run box27773_15_gram10_left_eq box27773_15_gram10_right_eq box27773_15_gram11_checked box27773_15_gram24_checked

def box27773_15_gram2 : Tree 12 := .split 0 0x0 0 5 (77740127095028) box27773_15_gram3 box27773_15_gram10
private theorem box27773_15_gram2_checked : box27773_15_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram2_run box27773_15_gram2_left_eq box27773_15_gram2_right_eq box27773_15_gram3_checked box27773_15_gram10_checked

def box27773_15_gram1 : Tree 12 := .split 0 0x0 1 2 (93259581437970) box27773_15_gram2 box27773_15_gram53
private theorem box27773_15_gram1_checked : box27773_15_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram1_run box27773_15_gram1_left_eq box27773_15_gram1_right_eq box27773_15_gram2_checked box27773_15_gram53_checked

def box27773_15_gram68 : Tree 12 := .split 1 0x4051 1 2 (61567976695786) box27773_15_gram69 box27773_15_gram86
private theorem box27773_15_gram68_checked : box27773_15_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram68_run box27773_15_gram68_left_eq box27773_15_gram68_right_eq box27773_15_gram69_checked box27773_15_gram86_checked

def box27773_15_gram67 : Tree 12 := .split 0 0x0 0 5 (165712614131302) box27773_15_gram68 box27773_15_gram105
private theorem box27773_15_gram67_checked : box27773_15_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram67_run box27773_15_gram67_left_eq box27773_15_gram67_right_eq box27773_15_gram68_checked box27773_15_gram105_checked

def box27773_15_gram66 : Tree 12 := .split 0 0x0 1 2 (93259581437970) box27773_15_gram67 box27773_15_gram110
private theorem box27773_15_gram66_checked : box27773_15_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram66_run box27773_15_gram66_left_eq box27773_15_gram66_right_eq box27773_15_gram67_checked box27773_15_gram110_checked

def box27773_15_gram0 : Tree 12 := .split 10 0x2130321021303210a6b4b764b2649264a7812130 0 5 (121726370613165) box27773_15_gram1 box27773_15_gram66
private theorem box27773_15_gram0_checked : box27773_15_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_start = true :=
  Tree.checkToFrom_split_eq box27773_15_gram0_run box27773_15_gram0_left_eq box27773_15_gram0_right_eq box27773_15_gram1_checked box27773_15_gram66_checked

def box27773_15 : CoherenceTree 12 := .box box27773_15_gram0

theorem box27773_15_checked : box27773_15.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27773_15_gram0)
    box27773_15_start_eq box27773_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

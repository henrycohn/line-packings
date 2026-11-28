module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.box27970_14_gram114

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_14_gram6 : Tree 12 := .split 0 0x0 1 11 (54649763929171) box27970_14_gram7 box27970_14_gram30
private theorem box27970_14_gram6_checked : box27970_14_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram6_run box27970_14_gram6_left_eq box27970_14_gram6_right_eq box27970_14_gram7_checked box27970_14_gram30_checked

def box27970_14_gram2 : Tree 12 := .split 0 0x0 3 11 (-164191656871557) box27970_14_gram3 box27970_14_gram6
private theorem box27970_14_gram2_checked : box27970_14_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram2_run box27970_14_gram2_left_eq box27970_14_gram2_right_eq box27970_14_gram3_checked box27970_14_gram6_checked

def box27970_14_gram1 : Tree 12 := .split 1 0xb183 1 11 (80521165599633) box27970_14_gram2 box27970_14_gram45
private theorem box27970_14_gram1_checked : box27970_14_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram1_run box27970_14_gram1_left_eq box27970_14_gram1_right_eq box27970_14_gram2_checked box27970_14_gram45_checked

def box27970_14_gram49 : Tree 12 := .split 0 0x0 3 11 (-96485009565134) box27970_14_gram50 box27970_14_gram65
private theorem box27970_14_gram49_checked : box27970_14_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram49_run box27970_14_gram49_left_eq box27970_14_gram49_right_eq box27970_14_gram50_checked box27970_14_gram65_checked

def box27970_14_gram81 : Tree 12 := .split 0 0x0 1 11 (92612717514093) box27970_14_gram82 box27970_14_gram93
private theorem box27970_14_gram81_checked : box27970_14_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram81_run box27970_14_gram81_left_eq box27970_14_gram81_right_eq box27970_14_gram82_checked box27970_14_gram93_checked

def box27970_14_gram96 : Tree 12 := .split 1 0x43b8 1 11 (92612717514093) box27970_14_gram97 box27970_14_gram104
private theorem box27970_14_gram96_checked : box27970_14_gram96.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram96_run box27970_14_gram96_left_eq box27970_14_gram96_right_eq box27970_14_gram97_checked box27970_14_gram104_checked

def box27970_14_gram80 : Tree 12 := .split 1 0xb451 3 11 (-96485009565134) box27970_14_gram81 box27970_14_gram96
private theorem box27970_14_gram80_checked : box27970_14_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram80_run box27970_14_gram80_left_eq box27970_14_gram80_right_eq box27970_14_gram81_checked box27970_14_gram96_checked

def box27970_14_gram48 : Tree 12 := .split 0 0x0 1 11 (71334599095632) box27970_14_gram49 box27970_14_gram80
private theorem box27970_14_gram48_checked : box27970_14_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram48_run box27970_14_gram48_left_eq box27970_14_gram48_right_eq box27970_14_gram49_checked box27970_14_gram80_checked

def box27970_14_gram47 : Tree 12 := .split 0 0x0 3 11 (-73916127129659) box27970_14_gram48 box27970_14_gram113
private theorem box27970_14_gram47_checked : box27970_14_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram47_run box27970_14_gram47_left_eq box27970_14_gram47_right_eq box27970_14_gram48_checked box27970_14_gram113_checked

def box27970_14_gram46 : Tree 12 := .split 0 0x0 1 11 (113890835932555) box27970_14_gram47 box27970_14_gram114
private theorem box27970_14_gram46_checked : box27970_14_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram46_run box27970_14_gram46_left_eq box27970_14_gram46_right_eq box27970_14_gram47_checked box27970_14_gram114_checked

def box27970_14_gram0 : Tree 12 := .split 12 0x32102130321021303210213032102130321096a5a395b195 3 11 (-119053892000608) box27970_14_gram1 box27970_14_gram46
private theorem box27970_14_gram0_checked : box27970_14_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_start = true :=
  Tree.checkToFrom_split_eq box27970_14_gram0_run box27970_14_gram0_left_eq box27970_14_gram0_right_eq box27970_14_gram1_checked box27970_14_gram46_checked

def box27970_14 : CoherenceTree 12 := .box box27970_14_gram0

theorem box27970_14_checked : box27970_14.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27970_14_gram0)
    box27970_14_start_eq box27970_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

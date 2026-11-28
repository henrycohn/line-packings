module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.box27658_2_gram108

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27658_2_gram16 : Tree 12 := .split 2 0x80717130 1 7 (-128830990257416) box27658_2_gram17 box27658_2_gram22
private theorem box27658_2_gram16_checked : box27658_2_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram16_run box27658_2_gram16_left_eq box27658_2_gram16_right_eq box27658_2_gram17_checked box27658_2_gram22_checked

def box27658_2_gram2 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27658_2_gram3 box27658_2_gram16
private theorem box27658_2_gram2_checked : box27658_2_gram2.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram2_run box27658_2_gram2_left_eq box27658_2_gram2_right_eq box27658_2_gram3_checked box27658_2_gram16_checked

def box27658_2_gram50 : Tree 12 := .split 1 0x5471 0 7 (86682027774670) box27658_2_gram51 box27658_2_gram58
private theorem box27658_2_gram50_checked : box27658_2_gram50.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram50_run box27658_2_gram50_left_eq box27658_2_gram50_right_eq box27658_2_gram51_checked box27658_2_gram58_checked

def box27658_2_gram49 : Tree 12 := .split 0 0x0 1 7 (-59873630852592) box27658_2_gram50 box27658_2_gram85
private theorem box27658_2_gram49_checked : box27658_2_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram49_run box27658_2_gram49_left_eq box27658_2_gram49_right_eq box27658_2_gram50_checked box27658_2_gram85_checked

def box27658_2_gram47 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27658_2_gram48 box27658_2_gram49
private theorem box27658_2_gram47_checked : box27658_2_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram47_run box27658_2_gram47_left_eq box27658_2_gram47_right_eq box27658_2_gram48_checked box27658_2_gram49_checked

def box27658_2_gram1 : Tree 12 := .split 0 0x0 1 7 (-103993731781297) box27658_2_gram2 box27658_2_gram47
private theorem box27658_2_gram1_checked : box27658_2_gram1.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram1_run box27658_2_gram1_left_eq box27658_2_gram1_right_eq box27658_2_gram2_checked box27658_2_gram47_checked

def box27658_2_gram86 : Tree 12 := .split 0 0x0 1 7 (-77352350842874) box27658_2_gram87 box27658_2_gram108
private theorem box27658_2_gram86_checked : box27658_2_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram86_run box27658_2_gram86_left_eq box27658_2_gram86_right_eq box27658_2_gram87_checked box27658_2_gram108_checked

def box27658_2_gram0 : Tree 12 := .split 5 0xb18495637653a1526152 0 7 (110324860391599) box27658_2_gram1 box27658_2_gram86
private theorem box27658_2_gram0_checked : box27658_2_gram0.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_start = true :=
  Tree.checkToFrom_split_eq box27658_2_gram0_run box27658_2_gram0_left_eq box27658_2_gram0_right_eq box27658_2_gram1_checked box27658_2_gram86_checked

def box27658_2 : CoherenceTree 12 := .box box27658_2_gram0

theorem box27658_2_checked : box27658_2.withAngles row27658Pattern row27658Orientation.signs row27658Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27658Pattern) (s := row27658Orientation.signs) (cuts := row27658Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27658_2_gram0)
    box27658_2_start_eq box27658_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

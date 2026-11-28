module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.box21891_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.box21891_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.box21891_13_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.box21891_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.box21891_13_gram46

/-! # Gram checks for row 21891 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_13_gram10 : Tree 12 := .split 7 0x2153437270323210215332102153 2 4 (-86676697768829) box21891_13_gram11 box21891_13_gram22
private theorem box21891_13_gram10_checked : box21891_13_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram10_run box21891_13_gram10_left_eq box21891_13_gram10_right_eq box21891_13_gram11_checked box21891_13_gram22_checked

def box21891_13_gram9 : Tree 12 := .split 0 0x0 1 2 (86924766619247) box21891_13_gram10 box21891_13_gram31
private theorem box21891_13_gram9_checked : box21891_13_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram9_run box21891_13_gram9_left_eq box21891_13_gram9_right_eq box21891_13_gram10_checked box21891_13_gram31_checked

def box21891_13_gram8 : Tree 12 := .split 0 0x0 2 4 (-67011895879995) box21891_13_gram9 box21891_13_gram46
private theorem box21891_13_gram8_checked : box21891_13_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram8_run box21891_13_gram8_left_eq box21891_13_gram8_right_eq box21891_13_gram9_checked box21891_13_gram46_checked

def box21891_13_gram0 : Tree 12 := .split 2 0x95628531 2 4 (-106341499657662) box21891_13_gram1 box21891_13_gram8
private theorem box21891_13_gram0_checked : box21891_13_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_start = true :=
  Tree.checkToFrom_split_eq box21891_13_gram0_run box21891_13_gram0_left_eq box21891_13_gram0_right_eq box21891_13_gram1_checked box21891_13_gram8_checked

def box21891_13 : CoherenceTree 12 := .box box21891_13_gram0

theorem box21891_13_checked : box21891_13.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21891_13_gram0)
    box21891_13_start_eq box21891_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

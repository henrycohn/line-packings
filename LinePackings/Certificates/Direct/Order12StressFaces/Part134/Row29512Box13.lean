module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.box29512_13_gram166

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_13_gram123 : Tree 12 := .split 0 0x0 0 8 (186800457873884) box29512_13_gram124 box29512_13_gram137
private theorem box29512_13_gram123_checked : box29512_13_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram123_run box29512_13_gram123_left_eq box29512_13_gram123_right_eq box29512_13_gram124_checked box29512_13_gram137_checked

def box29512_13_gram67 : Tree 12 := .split 1 0x8340 4 8 (-95661427252296) box29512_13_gram68 box29512_13_gram123
private theorem box29512_13_gram67_checked : box29512_13_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram67_run box29512_13_gram67_left_eq box29512_13_gram67_right_eq box29512_13_gram68_checked box29512_13_gram123_checked

def box29512_13_gram57 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box29512_13_gram58 box29512_13_gram67
private theorem box29512_13_gram57_checked : box29512_13_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram57_run box29512_13_gram57_left_eq box29512_13_gram57_right_eq box29512_13_gram58_checked box29512_13_gram67_checked

def box29512_13_gram56 : Tree 12 := .split 0 0x0 4 8 (-73001715535640) box29512_13_gram57 box29512_13_gram166
private theorem box29512_13_gram56_checked : box29512_13_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram56_run box29512_13_gram56_left_eq box29512_13_gram56_right_eq box29512_13_gram57_checked box29512_13_gram166_checked

def box29512_13_gram48 : Tree 12 := .split 0 0x0 0 8 (120321873988820) box29512_13_gram49 box29512_13_gram56
private theorem box29512_13_gram48_checked : box29512_13_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram48_run box29512_13_gram48_left_eq box29512_13_gram48_right_eq box29512_13_gram49_checked box29512_13_gram56_checked

def box29512_13_gram0 : Tree 12 := .split 10 0xa740a986a253a153a04342703270734071407310 4 8 (-118321138968951) box29512_13_gram1 box29512_13_gram48
private theorem box29512_13_gram0_checked : box29512_13_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_start = true :=
  Tree.checkToFrom_split_eq box29512_13_gram0_run box29512_13_gram0_left_eq box29512_13_gram0_right_eq box29512_13_gram1_checked box29512_13_gram48_checked

def box29512_13 : CoherenceTree 12 := .box box29512_13_gram0

theorem box29512_13_checked : box29512_13.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29512_13_gram0)
    box29512_13_start_eq box29512_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

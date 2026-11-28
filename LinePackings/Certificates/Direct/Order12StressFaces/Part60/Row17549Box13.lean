module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.box17549_13_gram46

/-! # Gram checks for row 17549 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_13_gram25 : Tree 12 := .split 1 0x3210 1 5 (186800457873884) box17549_13_gram26 box17549_13_gram37
private theorem box17549_13_gram25_checked : box17549_13_gram25.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram25_run box17549_13_gram25_left_eq box17549_13_gram25_right_eq box17549_13_gram26_checked box17549_13_gram37_checked

def box17549_13_gram19 : Tree 12 := .split 0 0x0 1 2 (61286407895862) box17549_13_gram20 box17549_13_gram25
private theorem box17549_13_gram19_checked : box17549_13_gram19.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram19_run box17549_13_gram19_left_eq box17549_13_gram19_right_eq box17549_13_gram20_checked box17549_13_gram25_checked

def box17549_13_gram5 : Tree 12 := .split 2 0x40313210 1 5 (164640929912196) box17549_13_gram6 box17549_13_gram19
private theorem box17549_13_gram5_checked : box17549_13_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_13_gram5_run box17549_13_gram5_left_eq box17549_13_gram5_right_eq box17549_13_gram6_checked box17549_13_gram19_checked

def box17549_13_gram4 : Tree 12 := .split 1 0x4265 1 2 (91611540559708) box17549_13_gram5 box17549_13_gram46
private theorem box17549_13_gram4_checked : box17549_13_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram4_run box17549_13_gram4_left_eq box17549_13_gram4_right_eq box17549_13_gram5_checked box17549_13_gram46_checked

def box17549_13_gram0 : Tree 12 := .split 1 0xb062 1 5 (120321873988820) box17549_13_gram1 box17549_13_gram4
private theorem box17549_13_gram0_checked : box17549_13_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_start = true :=
  Tree.checkToFrom_split_eq box17549_13_gram0_run box17549_13_gram0_left_eq box17549_13_gram0_right_eq box17549_13_gram1_checked box17549_13_gram4_checked

def box17549_13 : CoherenceTree 12 := .box box17549_13_gram0

theorem box17549_13_checked : box17549_13.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17549_13_gram0)
    box17549_13_start_eq box17549_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

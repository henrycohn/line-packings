module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.box11439_13_gram80

/-! # Gram checks for row 11439 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11439_13_gram5 : Tree 12 := .split 4 0x6072708387a3a753 3 5 (-71452509214338) box11439_13_gram6 box11439_13_gram21
private theorem box11439_13_gram5_checked : box11439_13_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram5_run box11439_13_gram5_left_eq box11439_13_gram5_right_eq box11439_13_gram6_checked box11439_13_gram21_checked

def box11439_13_gram4 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box11439_13_gram5 box11439_13_gram32
private theorem box11439_13_gram4_checked : box11439_13_gram4.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram4_run box11439_13_gram4_left_eq box11439_13_gram4_right_eq box11439_13_gram5_checked box11439_13_gram32_checked

def box11439_13_gram3 : Tree 12 := .split 0 0x0 0 5 (113807947509048) box11439_13_gram4 box11439_13_gram59
private theorem box11439_13_gram3_checked : box11439_13_gram3.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram3_run box11439_13_gram3_left_eq box11439_13_gram3_right_eq box11439_13_gram4_checked box11439_13_gram59_checked

def box11439_13_gram1 : Tree 12 := .split 0 0x0 3 5 (-115222726326348) box11439_13_gram2 box11439_13_gram3
private theorem box11439_13_gram1_checked : box11439_13_gram1.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram1_run box11439_13_gram1_left_eq box11439_13_gram1_right_eq box11439_13_gram2_checked box11439_13_gram3_checked

def box11439_13_gram0 : Tree 12 := .split 7 0x2130403132704253b37263725072 3 10 (-118321138968951) box11439_13_gram1 box11439_13_gram80
private theorem box11439_13_gram0_checked : box11439_13_gram0.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_start = true :=
  Tree.checkToFrom_split_eq box11439_13_gram0_run box11439_13_gram0_left_eq box11439_13_gram0_right_eq box11439_13_gram1_checked box11439_13_gram80_checked

def box11439_13 : CoherenceTree 12 := .box box11439_13_gram0

theorem box11439_13_checked : box11439_13.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11439Pattern) (s := row11439Orientation.signs) (cuts := row11439Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11439_13_gram0)
    box11439_13_start_eq box11439_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

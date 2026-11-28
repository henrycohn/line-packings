module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.box11987_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.box11987_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.box11987_13_gram52

/-! # Gram checks for row 11987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_13_gram1 : Tree 12 := .split 0 0x0 0 5 (113807947509048) box11987_13_gram2 box11987_13_gram37
private theorem box11987_13_gram1_checked : box11987_13_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram1_run box11987_13_gram1_left_eq box11987_13_gram1_right_eq box11987_13_gram2_checked box11987_13_gram37_checked

def box11987_13_gram0 : Tree 12 := .split 5 0x70323270403153a8b8a5 0 7 (118105759314575) box11987_13_gram1 box11987_13_gram52
private theorem box11987_13_gram0_checked : box11987_13_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_start = true :=
  Tree.checkToFrom_split_eq box11987_13_gram0_run box11987_13_gram0_left_eq box11987_13_gram0_right_eq box11987_13_gram1_checked box11987_13_gram52_checked

def box11987_13 : CoherenceTree 12 := .box box11987_13_gram0

theorem box11987_13_checked : box11987_13.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11987_13_gram0)
    box11987_13_start_eq box11987_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

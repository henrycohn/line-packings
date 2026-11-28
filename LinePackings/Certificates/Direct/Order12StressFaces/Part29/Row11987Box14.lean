module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.box11987_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.box11987_14_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.box11987_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.box11987_14_gram54

/-! # Gram checks for row 11987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_14_gram2 : Tree 12 := .split 0 0x0 0 7 (75531442541374) box11987_14_gram3 box11987_14_gram10
private theorem box11987_14_gram2_checked : box11987_14_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram2_run box11987_14_gram2_left_eq box11987_14_gram2_right_eq box11987_14_gram3_checked box11987_14_gram10_checked

def box11987_14_gram1 : Tree 12 := .split 2 0x21304071 0 5 (113890835932555) box11987_14_gram2 box11987_14_gram39
private theorem box11987_14_gram1_checked : box11987_14_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram1_run box11987_14_gram1_left_eq box11987_14_gram1_right_eq box11987_14_gram2_checked box11987_14_gram39_checked

def box11987_14_gram0 : Tree 12 := .split 5 0x403153a8b8a563724371 0 7 (118345366252075) box11987_14_gram1 box11987_14_gram54
private theorem box11987_14_gram0_checked : box11987_14_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_start = true :=
  Tree.checkToFrom_split_eq box11987_14_gram0_run box11987_14_gram0_left_eq box11987_14_gram0_right_eq box11987_14_gram1_checked box11987_14_gram54_checked

def box11987_14 : CoherenceTree 12 := .box box11987_14_gram0

theorem box11987_14_checked : box11987_14.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11987_14_gram0)
    box11987_14_start_eq box11987_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

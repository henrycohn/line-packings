module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.box11987_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.box11987_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.box11987_12_gram50

/-! # Gram checks for row 11987 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_12_gram1 : Tree 12 := .split 0 0x0 0 5 (113718984572452) box11987_12_gram2 box11987_12_gram35
private theorem box11987_12_gram1_checked : box11987_12_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram1_run box11987_12_gram1_left_eq box11987_12_gram1_right_eq box11987_12_gram2_checked box11987_12_gram35_checked

def box11987_12_gram0 : Tree 12 := .split 3 0x403153a8b8a5 0 7 (117852488094352) box11987_12_gram1 box11987_12_gram50
private theorem box11987_12_gram0_checked : box11987_12_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_start = true :=
  Tree.checkToFrom_split_eq box11987_12_gram0_run box11987_12_gram0_left_eq box11987_12_gram0_right_eq box11987_12_gram1_checked box11987_12_gram50_checked

def box11987_12 : CoherenceTree 12 := .box box11987_12_gram0

theorem box11987_12_checked : box11987_12.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11987_12_gram0)
    box11987_12_start_eq box11987_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

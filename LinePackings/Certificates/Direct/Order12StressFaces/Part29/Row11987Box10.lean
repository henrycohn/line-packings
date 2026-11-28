module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.box11987_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.box11987_10_gram34

/-! # Gram checks for row 11987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_10_gram0 : Tree 12 := .split 2 0xb8a54031 0 5 (113523452323222) box11987_10_gram1 box11987_10_gram34
private theorem box11987_10_gram0_checked : box11987_10_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_start = true :=
  Tree.checkToFrom_split_eq box11987_10_gram0_run box11987_10_gram0_left_eq box11987_10_gram0_right_eq box11987_10_gram1_checked box11987_10_gram34_checked

def box11987_10 : CoherenceTree 12 := .box box11987_10_gram0

theorem box11987_10_checked : box11987_10.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11987_10_gram0)
    box11987_10_start_eq box11987_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

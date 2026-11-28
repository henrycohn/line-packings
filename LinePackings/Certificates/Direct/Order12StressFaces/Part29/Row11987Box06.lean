module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.box11987_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.box11987_6_gram26

/-! # Gram checks for row 11987 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_6_gram0 : Tree 12 := .split 4 0x213053a8b8a54031 0 5 (113065928756824) box11987_6_gram1 box11987_6_gram26
private theorem box11987_6_gram0_checked : box11987_6_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_start = true :=
  Tree.checkToFrom_split_eq box11987_6_gram0_run box11987_6_gram0_left_eq box11987_6_gram0_right_eq box11987_6_gram1_checked box11987_6_gram26_checked

def box11987_6 : CoherenceTree 12 := .box box11987_6_gram0

theorem box11987_6_checked : box11987_6.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11987_6_gram0)
    box11987_6_start_eq box11987_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

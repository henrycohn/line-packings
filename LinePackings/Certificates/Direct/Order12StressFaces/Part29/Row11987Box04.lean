module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.box11987_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04.box11987_4_gram26

/-! # Gram checks for row 11987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_4_gram0 : Tree 12 := .split 5 0x213053a8b8a5b0724031 0 5 (111770001300543) box11987_4_gram1 box11987_4_gram26
private theorem box11987_4_gram0_checked : box11987_4_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_4_start = true :=
  Tree.checkToFrom_split_eq box11987_4_gram0_run box11987_4_gram0_left_eq box11987_4_gram0_right_eq box11987_4_gram1_checked box11987_4_gram26_checked

def box11987_4 : CoherenceTree 12 := .box box11987_4_gram0

theorem box11987_4_checked : box11987_4.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11987_4_gram0)
    box11987_4_start_eq box11987_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

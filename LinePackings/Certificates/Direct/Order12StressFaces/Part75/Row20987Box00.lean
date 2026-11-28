module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.box20987_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.box20987_0_gram14

/-! # Gram checks for row 20987 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_0_gram0 : Tree 12 := .split 15 0x2130321021533210215321303210215354712130b4758531326063406310 0 11 (60715279607634) box20987_0_gram1 box20987_0_gram14
private theorem box20987_0_gram0_checked : box20987_0_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_start = true :=
  Tree.checkToFrom_split_eq box20987_0_gram0_run box20987_0_gram0_left_eq box20987_0_gram0_right_eq box20987_0_gram1_checked box20987_0_gram14_checked

def box20987_0 : CoherenceTree 12 := .box box20987_0_gram0

theorem box20987_0_checked : box20987_0.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box20987_0_gram0)
    box20987_0_start_eq box20987_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

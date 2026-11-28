module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14.box19567_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14.box19567_14_gram8

/-! # Gram checks for row 19567 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19567_14_gram0 : Tree 12 := .split 9 0x2130321091a4a1742153ba71635132512130 3 9 (119053892000608) box19567_14_gram1 box19567_14_gram8
private theorem box19567_14_gram0_checked : box19567_14_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_start = true :=
  Tree.checkToFrom_split_eq box19567_14_gram0_run box19567_14_gram0_left_eq box19567_14_gram0_right_eq box19567_14_gram1_checked box19567_14_gram8_checked

def box19567_14 : CoherenceTree 12 := .box box19567_14_gram0

theorem box19567_14_checked : box19567_14.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19567_14_gram0)
    box19567_14_start_eq box19567_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

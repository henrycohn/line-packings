module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.box19567_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.box19567_15_gram8

/-! # Gram checks for row 19567 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19567_15_gram0 : Tree 12 := .split 15 0x2153213032102130321091a4a174215332102153ba716351325121303210 3 9 (119787614801520) box19567_15_gram1 box19567_15_gram8
private theorem box19567_15_gram0_checked : box19567_15_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_start = true :=
  Tree.checkToFrom_split_eq box19567_15_gram0_run box19567_15_gram0_left_eq box19567_15_gram0_right_eq box19567_15_gram1_checked box19567_15_gram8_checked

def box19567_15 : CoherenceTree 12 := .box box19567_15_gram0

theorem box19567_15_checked : box19567_15.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19567_15_gram0)
    box19567_15_start_eq box19567_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

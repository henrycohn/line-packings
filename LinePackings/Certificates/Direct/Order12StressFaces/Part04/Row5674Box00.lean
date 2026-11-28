module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.box5674_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.box5674_0_gram38

/-! # Gram checks for row 5674 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_0_gram0 : Tree 12 := .split 11 0x2130326121303210213032612130321072a5a295b163 7 9 (-108883598559678) box5674_0_gram1 box5674_0_gram38
private theorem box5674_0_gram0_checked : box5674_0_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_start = true :=
  Tree.checkToFrom_split_eq box5674_0_gram0_run box5674_0_gram0_left_eq box5674_0_gram0_right_eq box5674_0_gram1_checked box5674_0_gram38_checked

def box5674_0 : CoherenceTree 12 := .box box5674_0_gram0

theorem box5674_0_checked : box5674_0.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5674_0_gram0)
    box5674_0_start_eq box5674_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

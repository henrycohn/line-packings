module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.box5188_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.box5188_6_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.box5188_6_gram32

/-! # Gram checks for row 5188 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_6_gram1 : Tree 12 := .split 11 0x21303210603232617230213032103261213032103261 3 9 (-110112803429667) box5188_6_gram2 box5188_6_gram13
private theorem box5188_6_gram1_checked : box5188_6_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_6_gram1_run box5188_6_gram1_left_eq box5188_6_gram1_right_eq box5188_6_gram2_checked box5188_6_gram13_checked

def box5188_6_gram0 : Tree 12 := .split 19 0x213032103261403121304371326121303210714321303210b48575a465b24371326121303210 2 9 (113219021286510) box5188_6_gram1 box5188_6_gram32
private theorem box5188_6_gram0_checked : box5188_6_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_start = true :=
  Tree.checkToFrom_split_eq box5188_6_gram0_run box5188_6_gram0_left_eq box5188_6_gram0_right_eq box5188_6_gram1_checked box5188_6_gram32_checked

def box5188_6 : CoherenceTree 12 := .box box5188_6_gram0

theorem box5188_6_checked : box5188_6.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5188_6_gram0)
    box5188_6_start_eq box5188_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

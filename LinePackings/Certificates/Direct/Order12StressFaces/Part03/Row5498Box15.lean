module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.box5498_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.box5498_15_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.box5498_15_gram96

/-! # Gram checks for row 5498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_15_gram1 : Tree 12 := .split 20 0x21303210603232612130321072633261213032103261213032103261213032103261213032102130 3 8 (115344141586572) box5498_15_gram2 box5498_15_gram71
private theorem box5498_15_gram1_checked : box5498_15_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram1_run box5498_15_gram1_left_eq box5498_15_gram1_right_eq box5498_15_gram2_checked box5498_15_gram71_checked

def box5498_15_gram0 : Tree 12 := .split 16 0xb163716332612130321076b332612130b37676b3a8b7a3b783b7b376b49575a4 2 8 (-119787614801521) box5498_15_gram1 box5498_15_gram96
private theorem box5498_15_gram0_checked : box5498_15_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_start = true :=
  Tree.checkToFrom_split_eq box5498_15_gram0_run box5498_15_gram0_left_eq box5498_15_gram0_right_eq box5498_15_gram1_checked box5498_15_gram96_checked

def box5498_15 : CoherenceTree 12 := .box box5498_15_gram0

theorem box5498_15_checked : box5498_15.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5498_15_gram0)
    box5498_15_start_eq box5498_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.box5498_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.box5498_13_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.box5498_13_gram86

/-! # Gram checks for row 5498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_13_gram1 : Tree 12 := .split 15 0x326121303210603232612130321072633261213032103261213032612130 3 8 (115210183657349) box5498_13_gram2 box5498_13_gram61
private theorem box5498_13_gram1_checked : box5498_13_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram1_run box5498_13_gram1_left_eq box5498_13_gram1_right_eq box5498_13_gram2_checked box5498_13_gram61_checked

def box5498_13_gram0 : Tree 12 := .split 10 0xb163716376b383b7b376b49575a476b332614031 2 8 (-118321138968951) box5498_13_gram1 box5498_13_gram86
private theorem box5498_13_gram0_checked : box5498_13_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_start = true :=
  Tree.checkToFrom_split_eq box5498_13_gram0_run box5498_13_gram0_left_eq box5498_13_gram0_right_eq box5498_13_gram1_checked box5498_13_gram86_checked

def box5498_13 : CoherenceTree 12 := .box box5498_13_gram0

theorem box5498_13_checked : box5498_13.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5498_13_gram0)
    box5498_13_start_eq box5498_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.box5498_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.box5498_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box11.box5498_11_gram80

/-! # Gram checks for row 5498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_11_gram1 : Tree 12 := .split 6 0x603232612130321072632130 3 8 (115052523533644) box5498_11_gram2 box5498_11_gram55
private theorem box5498_11_gram1_checked : box5498_11_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_11_gram1_run box5498_11_gram1_left_eq box5498_11_gram1_right_eq box5498_11_gram2_checked box5498_11_gram55_checked

def box5498_11_gram0 : Tree 12 := .split 15 0xb163716332612130321076b33261213083b7b376b49575a476b332612130 2 8 (-116858542213403) box5498_11_gram1 box5498_11_gram80
private theorem box5498_11_gram0_checked : box5498_11_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_11_start = true :=
  Tree.checkToFrom_split_eq box5498_11_gram0_run box5498_11_gram0_left_eq box5498_11_gram0_right_eq box5498_11_gram1_checked box5498_11_gram80_checked

def box5498_11 : CoherenceTree 12 := .box box5498_11_gram0

theorem box5498_11_checked : box5498_11.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5498_11_gram0)
    box5498_11_start_eq box5498_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.box5498_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.box5498_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.box5498_12_gram84

/-! # Gram checks for row 5498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_12_gram1 : Tree 12 := .split 14 0x60322130321072633261213032103261213032103261213032102130 3 8 (115134239152676) box5498_12_gram2 box5498_12_gram59
private theorem box5498_12_gram1_checked : box5498_12_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram1_run box5498_12_gram1_left_eq box5498_12_gram1_right_eq box5498_12_gram2_checked box5498_12_gram59_checked

def box5498_12_gram0 : Tree 12 := .split 10 0xb16371633261213076b383b7b376b49575a476b3 2 8 (-117589355706549) box5498_12_gram1 box5498_12_gram84
private theorem box5498_12_gram0_checked : box5498_12_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_start = true :=
  Tree.checkToFrom_split_eq box5498_12_gram0_run box5498_12_gram0_left_eq box5498_12_gram0_right_eq box5498_12_gram1_checked box5498_12_gram84_checked

def box5498_12 : CoherenceTree 12 := .box box5498_12_gram0

theorem box5498_12_checked : box5498_12.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5498_12_gram0)
    box5498_12_start_eq box5498_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

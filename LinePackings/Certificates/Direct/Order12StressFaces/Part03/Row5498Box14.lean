module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.box5498_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.box5498_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.box5498_14_gram88

/-! # Gram checks for row 5498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_14_gram1 : Tree 12 := .split 11 0x60323210213032613210726321303210326121303210 3 8 (115280204358797) box5498_14_gram2 box5498_14_gram63
private theorem box5498_14_gram1_checked : box5498_14_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram1_run box5498_14_gram1_left_eq box5498_14_gram1_right_eq box5498_14_gram2_checked box5498_14_gram63_checked

def box5498_14_gram0 : Tree 12 := .split 19 0xb16371633261213032612130321076b332612130a3b783b7b376b49575a476b3326121303210 2 8 (-119053892000608) box5498_14_gram1 box5498_14_gram88
private theorem box5498_14_gram0_checked : box5498_14_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_start = true :=
  Tree.checkToFrom_split_eq box5498_14_gram0_run box5498_14_gram0_left_eq box5498_14_gram0_right_eq box5498_14_gram1_checked box5498_14_gram88_checked

def box5498_14 : CoherenceTree 12 := .box box5498_14_gram0

theorem box5498_14_checked : box5498_14.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5498_14_gram0)
    box5498_14_start_eq box5498_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

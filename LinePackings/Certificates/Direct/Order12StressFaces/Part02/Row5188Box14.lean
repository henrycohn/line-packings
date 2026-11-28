module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.box5188_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.box5188_14_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.box5188_14_gram48

/-! # Gram checks for row 5188 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_14_gram1 : Tree 12 := .split 22 0x4210321021303261321072302130321032612130321032612130321032612130321032612130326121303210 3 9 (-110313544109277) box5188_14_gram2 box5188_14_gram15
private theorem box5188_14_gram1_checked : box5188_14_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram1_run box5188_14_gram1_left_eq box5188_14_gram1_right_eq box5188_14_gram2_checked box5188_14_gram15_checked

def box5188_14_gram0 : Tree 12 := .split 6 0x403192b575a4714365b24371 2 9 (115280204358797) box5188_14_gram1 box5188_14_gram48
private theorem box5188_14_gram0_checked : box5188_14_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_start = true :=
  Tree.checkToFrom_split_eq box5188_14_gram0_run box5188_14_gram0_left_eq box5188_14_gram0_right_eq box5188_14_gram1_checked box5188_14_gram48_checked

def box5188_14 : CoherenceTree 12 := .box box5188_14_gram0

theorem box5188_14_checked : box5188_14.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5188_14_gram0)
    box5188_14_start_eq box5188_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

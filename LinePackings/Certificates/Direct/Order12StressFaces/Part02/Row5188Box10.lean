module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.box5188_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.box5188_10_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.box5188_10_gram38

/-! # Gram checks for row 5188 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_10_gram1 : Tree 12 := .split 19 0x3210213032103261723021303210326121303210326121303210326121303210326121303210 3 9 (-110227838878522) box5188_10_gram2 box5188_10_gram15
private theorem box5188_10_gram1_checked : box5188_10_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram1_run box5188_10_gram1_left_eq box5188_10_gram1_right_eq box5188_10_gram2_checked box5188_10_gram15_checked

def box5188_10_gram0 : Tree 12 := .split 13 0x2130321071434371326140312130321075a4714365b243713261 2 9 (114965182942012) box5188_10_gram1 box5188_10_gram38
private theorem box5188_10_gram0_checked : box5188_10_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_start = true :=
  Tree.checkToFrom_split_eq box5188_10_gram0_run box5188_10_gram0_left_eq box5188_10_gram0_right_eq box5188_10_gram1_checked box5188_10_gram38_checked

def box5188_10 : CoherenceTree 12 := .box box5188_10_gram0

theorem box5188_10_checked : box5188_10.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5188_10_gram0)
    box5188_10_start_eq box5188_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

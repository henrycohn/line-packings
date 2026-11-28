module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.box5188_8_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.box5188_8_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.box5188_8_gram38

/-! # Gram checks for row 5188 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_8_gram1 : Tree 12 := .split 11 0x21303210213060323261723021303210326121303210 3 9 (-110174302327871) box5188_8_gram2 box5188_8_gram15
private theorem box5188_8_gram1_checked : box5188_8_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram1_run box5188_8_gram1_left_eq box5188_8_gram1_right_eq box5188_8_gram2_checked box5188_8_gram15_checked

def box5188_8_gram0 : Tree 12 := .split 18 0x32614031213032103261213032107143437132612130321075a4714365b2326121303210 2 9 (114671920349500) box5188_8_gram1 box5188_8_gram38
private theorem box5188_8_gram0_checked : box5188_8_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_start = true :=
  Tree.checkToFrom_split_eq box5188_8_gram0_run box5188_8_gram0_left_eq box5188_8_gram0_right_eq box5188_8_gram1_checked box5188_8_gram38_checked

def box5188_8 : CoherenceTree 12 := .box box5188_8_gram0

theorem box5188_8_checked : box5188_8.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5188_8_gram0)
    box5188_8_start_eq box5188_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

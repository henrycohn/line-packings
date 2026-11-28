module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.box5188_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.box5188_9_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.box5188_9_gram38

/-! # Gram checks for row 5188 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5188_9_gram1 : Tree 12 := .split 14 0x32102130326172302130321021303261213032103261213032103261 3 9 (-110202030384078) box5188_9_gram2 box5188_9_gram15
private theorem box5188_9_gram1_checked : box5188_9_gram1.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram1_run box5188_9_gram1_left_eq box5188_9_gram1_right_eq box5188_9_gram2_checked box5188_9_gram15_checked

def box5188_9_gram0 : Tree 12 := .split 10 0x403121303210714365b24371326175a471434371 2 9 (114872357371953) box5188_9_gram1 box5188_9_gram38
private theorem box5188_9_gram0_checked : box5188_9_gram0.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_start = true :=
  Tree.checkToFrom_split_eq box5188_9_gram0_run box5188_9_gram0_left_eq box5188_9_gram0_right_eq box5188_9_gram1_checked box5188_9_gram38_checked

def box5188_9 : CoherenceTree 12 := .box box5188_9_gram0

theorem box5188_9_checked : box5188_9.withAngles row5188Pattern row5188Orientation.signs row5188Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5188Pattern) (s := row5188Orientation.signs) (cuts := row5188Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5188_9_gram0)
    box5188_9_start_eq box5188_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

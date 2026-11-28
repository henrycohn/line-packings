module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.box5148_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.box5148_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.box5148_15_gram40

/-! # Gram checks for row 5148 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5148_15_gram10 : Tree 12 := .split 10 0x21303210b3623261213032102130321021303210 3 10 (-87716135059858) box5148_15_gram11 box5148_15_gram40
private theorem box5148_15_gram10_checked : box5148_15_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram10_run box5148_15_gram10_left_eq box5148_15_gram10_right_eq box5148_15_gram11_checked box5148_15_gram40_checked

def box5148_15_gram0 : Tree 12 := .split 4 0x438132612130a183 2 10 (119787614801520) box5148_15_gram1 box5148_15_gram10
private theorem box5148_15_gram0_checked : box5148_15_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_start = true :=
  Tree.checkToFrom_split_eq box5148_15_gram0_run box5148_15_gram0_left_eq box5148_15_gram0_right_eq box5148_15_gram1_checked box5148_15_gram10_checked

def box5148_15 : CoherenceTree 12 := .box box5148_15_gram0

theorem box5148_15_checked : box5148_15.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5148_15_gram0)
    box5148_15_start_eq box5148_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

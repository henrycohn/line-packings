module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.box5148_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.box5148_14_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.box5148_14_gram38

/-! # Gram checks for row 5148 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5148_14_gram10 : Tree 12 := .split 8 0x21303210326121303210326121303210 3 10 (-87143645002853) box5148_14_gram11 box5148_14_gram38
private theorem box5148_14_gram10_checked : box5148_14_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram10_run box5148_14_gram10_left_eq box5148_14_gram10_right_eq box5148_14_gram11_checked box5148_14_gram38_checked

def box5148_14_gram0 : Tree 12 := .split 2 0x4381a183 2 10 (119053892000608) box5148_14_gram1 box5148_14_gram10
private theorem box5148_14_gram0_checked : box5148_14_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_start = true :=
  Tree.checkToFrom_split_eq box5148_14_gram0_run box5148_14_gram0_left_eq box5148_14_gram0_right_eq box5148_14_gram1_checked box5148_14_gram10_checked

def box5148_14 : CoherenceTree 12 := .box box5148_14_gram0

theorem box5148_14_checked : box5148_14.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5148_14_gram0)
    box5148_14_start_eq box5148_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

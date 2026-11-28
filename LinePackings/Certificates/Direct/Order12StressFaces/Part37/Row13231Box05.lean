module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.box13231_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.box13231_5_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.box13231_5_gram58

/-! # Gram checks for row 13231 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-103536750626720) box13231_5_gram2 box13231_5_gram29
private theorem box13231_5_gram1_checked : box13231_5_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram1_run box13231_5_gram1_left_eq box13231_5_gram1_right_eq box13231_5_gram2_checked box13231_5_gram29_checked

def box13231_5_gram0 : Tree 12 := .split 7 0x213032102130321021303210b697 3 4 (112494026408898) box13231_5_gram1 box13231_5_gram58
private theorem box13231_5_gram0_checked : box13231_5_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_start = true :=
  Tree.checkToFrom_split_eq box13231_5_gram0_run box13231_5_gram0_left_eq box13231_5_gram0_right_eq box13231_5_gram1_checked box13231_5_gram58_checked

def box13231_5 : CoherenceTree 12 := .box box13231_5_gram0

theorem box13231_5_checked : box13231_5.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13231_5_gram0)
    box13231_5_start_eq box13231_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

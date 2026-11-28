module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.box13231_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.box13231_4_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.box13231_4_gram52

/-! # Gram checks for row 13231 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_4_gram1 : Tree 12 := .split 0 0x0 4 7 (-103692110081250) box13231_4_gram2 box13231_4_gram25
private theorem box13231_4_gram1_checked : box13231_4_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram1_run box13231_4_gram1_left_eq box13231_4_gram1_right_eq box13231_4_gram2_checked box13231_4_gram25_checked

def box13231_4_gram0 : Tree 12 := .split 6 0x21303210213032102130b697 3 4 (111770001300543) box13231_4_gram1 box13231_4_gram52
private theorem box13231_4_gram0_checked : box13231_4_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_start = true :=
  Tree.checkToFrom_split_eq box13231_4_gram0_run box13231_4_gram0_left_eq box13231_4_gram0_right_eq box13231_4_gram1_checked box13231_4_gram52_checked

def box13231_4 : CoherenceTree 12 := .box box13231_4_gram0

theorem box13231_4_checked : box13231_4.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13231_4_gram0)
    box13231_4_start_eq box13231_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

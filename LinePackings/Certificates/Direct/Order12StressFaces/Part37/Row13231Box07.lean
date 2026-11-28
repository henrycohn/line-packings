module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.box13231_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.box13231_7_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.box13231_7_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.box13231_7_gram56

/-! # Gram checks for row 13231 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_7_gram21 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box13231_7_gram22 box13231_7_gram53
private theorem box13231_7_gram21_checked : box13231_7_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram21_run box13231_7_gram21_left_eq box13231_7_gram21_right_eq box13231_7_gram22_checked box13231_7_gram53_checked

def box13231_7_gram20 : Tree 12 := .split 0 0x0 3 4 (113188284582429) box13231_7_gram21 box13231_7_gram56
private theorem box13231_7_gram20_checked : box13231_7_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram20_run box13231_7_gram20_left_eq box13231_7_gram20_right_eq box13231_7_gram21_checked box13231_7_gram56_checked

def box13231_7_gram0 : Tree 12 := .split 7 0x213032102130321021303210b697 4 7 (-113944985933378) box13231_7_gram1 box13231_7_gram20
private theorem box13231_7_gram0_checked : box13231_7_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_start = true :=
  Tree.checkToFrom_split_eq box13231_7_gram0_run box13231_7_gram0_left_eq box13231_7_gram0_right_eq box13231_7_gram1_checked box13231_7_gram20_checked

def box13231_7 : CoherenceTree 12 := .box box13231_7_gram0

theorem box13231_7_checked : box13231_7.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13231_7_gram0)
    box13231_7_start_eq box13231_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

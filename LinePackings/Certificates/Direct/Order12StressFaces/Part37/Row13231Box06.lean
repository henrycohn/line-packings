module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.box13231_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.box13231_6_gram20

/-! # Gram checks for row 13231 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_6_gram0 : Tree 12 := .split 8 0x2130321021303210213032102130b697 4 7 (-113219021286511) box13231_6_gram1 box13231_6_gram20
private theorem box13231_6_gram0_checked : box13231_6_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_start = true :=
  Tree.checkToFrom_split_eq box13231_6_gram0_run box13231_6_gram0_left_eq box13231_6_gram0_right_eq box13231_6_gram1_checked box13231_6_gram20_checked

def box13231_6 : CoherenceTree 12 := .box box13231_6_gram0

theorem box13231_6_checked : box13231_6.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13231_6_gram0)
    box13231_6_start_eq box13231_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

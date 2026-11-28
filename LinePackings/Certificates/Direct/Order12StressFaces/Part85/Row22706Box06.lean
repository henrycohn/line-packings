module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.box22706_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.box22706_6_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.box22706_6_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06.box22706_6_gram20

/-! # Gram checks for row 22706 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_6_gram3 : Tree 12 := .split 1 0xa154 0 5 (163466032778168) box22706_6_gram4 box22706_6_gram5
private theorem box22706_6_gram3_checked : box22706_6_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_6_gram3_run box22706_6_gram3_left_eq box22706_6_gram3_right_eq box22706_6_gram4_checked box22706_6_gram5_checked

def box22706_6_gram1 : Tree 12 := .split 16 0x50212130321021532130321021532130321021532130321095a4215321303210 4 5 (69984104083915) box22706_6_gram2 box22706_6_gram3
private theorem box22706_6_gram1_checked : box22706_6_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_6_gram1_run box22706_6_gram1_left_eq box22706_6_gram1_right_eq box22706_6_gram2_checked box22706_6_gram3_checked

def box22706_6_gram0 : Tree 12 := .split 7 0x2153857153717351853164902130 4 5 (115447380884958) box22706_6_gram1 box22706_6_gram20
private theorem box22706_6_gram0_checked : box22706_6_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_6_start = true :=
  Tree.checkToFrom_split_eq box22706_6_gram0_run box22706_6_gram0_left_eq box22706_6_gram0_right_eq box22706_6_gram1_checked box22706_6_gram20_checked

def box22706_6 : CoherenceTree 12 := .box box22706_6_gram0

theorem box22706_6_checked : box22706_6.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22706_6_gram0)
    box22706_6_start_eq box22706_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

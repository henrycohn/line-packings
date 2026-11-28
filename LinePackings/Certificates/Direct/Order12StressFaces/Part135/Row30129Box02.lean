module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.box30129_2_gram108

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30129_2_gram4 : Tree 12 := .split 8 0x85baba8585baba8585baba8585baba85 4 5 (66588335732533) box30129_2_gram5 box30129_2_gram16
private theorem box30129_2_gram4_checked : box30129_2_gram4.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram4_run box30129_2_gram4_left_eq box30129_2_gram4_right_eq box30129_2_gram5_checked box30129_2_gram16_checked

def box30129_2_gram3 : Tree 12 := .split 0 0x0 5 8 (-79768569778822) box30129_2_gram4 box30129_2_gram39
private theorem box30129_2_gram3_checked : box30129_2_gram3.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram3_run box30129_2_gram3_left_eq box30129_2_gram3_right_eq box30129_2_gram4_checked box30129_2_gram39_checked

def box30129_2_gram2 : Tree 12 := .split 2 0xb4954295 2 8 (-127553589530170) box30129_2_gram3 box30129_2_gram44
private theorem box30129_2_gram2_checked : box30129_2_gram2.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram2_run box30129_2_gram2_left_eq box30129_2_gram2_right_eq box30129_2_gram3_checked box30129_2_gram44_checked

def box30129_2_gram1 : Tree 12 := .split 0 0x0 4 5 (112690954108126) box30129_2_gram2 box30129_2_gram59
private theorem box30129_2_gram1_checked : box30129_2_gram1.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram1_run box30129_2_gram1_left_eq box30129_2_gram1_right_eq box30129_2_gram2_checked box30129_2_gram59_checked

def box30129_2_gram0 : Tree 12 := .split 4 0x85ba82b581a465b2 2 8 (-50210988201028) box30129_2_gram1 box30129_2_gram108
private theorem box30129_2_gram0_checked : box30129_2_gram0.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_start = true :=
  Tree.checkToFrom_split_eq box30129_2_gram0_run box30129_2_gram0_left_eq box30129_2_gram0_right_eq box30129_2_gram1_checked box30129_2_gram108_checked

def box30129_2 : CoherenceTree 12 := .box box30129_2_gram0

theorem box30129_2_checked : box30129_2.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30129Pattern) (s := row30129Orientation.signs) (cuts := row30129Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30129_2_gram0)
    box30129_2_start_eq box30129_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

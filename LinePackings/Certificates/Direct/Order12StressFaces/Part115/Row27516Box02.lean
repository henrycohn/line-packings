module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.box27516_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.box27516_2_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.box27516_2_gram54

/-! # Gram checks for row 27516 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_2_gram20 : Tree 12 := .split 0 0x0 1 9 (125560671960009) box27516_2_gram21 box27516_2_gram54
private theorem box27516_2_gram20_checked : box27516_2_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram20_run box27516_2_gram20_left_eq box27516_2_gram20_right_eq box27516_2_gram21_checked box27516_2_gram54_checked

def box27516_2_gram0 : Tree 12 := .split 1 0x9184 5 9 (-103223365556491) box27516_2_gram1 box27516_2_gram20
private theorem box27516_2_gram0_checked : box27516_2_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_start = true :=
  Tree.checkToFrom_split_eq box27516_2_gram0_run box27516_2_gram0_left_eq box27516_2_gram0_right_eq box27516_2_gram1_checked box27516_2_gram20_checked

def box27516_2 : CoherenceTree 12 := .box box27516_2_gram0

theorem box27516_2_checked : box27516_2.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27516_2_gram0)
    box27516_2_start_eq box27516_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
